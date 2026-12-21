module

public import LeanLibrary.ComplexDynamics.FirstPhaseGeometry.Measure

/-! FirstPhaseGeometry — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstPhaseGeometry

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

def speed := 1/(16*(ZeroRayTurns.radius+1)^2)
def threshold := 100+32*34*5*(ZeroRayTurns.radius+1)^2

theorem radius_pos : 0 < ZeroRayTurns.radius := by unfold ZeroRayTurns.radius; positivity

theorem large : 100 ≤ threshold := by
  unfold threshold; exact le_add_of_nonneg_right (by positivity)

theorem facts (h : Measure a P) (hp : threshold ≤ P) :
    Shape a (-a.im) ∧ 17*(-a.im) ≤ 1 ∧
    1/5*(-a.im)^3 ≤ (param a).im ∧ (param a).im ≤ 34*(-a.im)^3 := by
  have hh := large.trans hp
  have hr : 0 < P := by linarith
  have hs : 0 < -a.im := pos_of_mul_pos_right (by linarith [h.lower] : 0 < P*(-a.im)) hr.le
  have hi : 17*(-a.im) ≤ 1 := by nlinarith [h.upper]
  have hl : 1/2 < a.re := by
    have hu := pos_of_mul_pos_right (by linarith [h.inner] : 0 < P^2*(2*a.re-1)) (sq_nonneg _)
    linarith
  have hu : a.re ≤ 3/4 := by
    by_contra! h₁
    nlinarith [h.outer,mul_le_mul_of_nonneg_left (show 1/2 ≤ 2*a.re-1 by linarith) (sq_nonneg P)]
  have g : Shape a (-a.im) := ⟨hs,by linarith,by simp,hl,hu⟩
  refine ⟨g,hi,?_⟩
  have h₂ : (1:ℝ)/5*(-a.im)^2 ≤ 2*a.re-1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith [h.inner,pow_le_pow_left₀ (mul_pos hr hs).le h.upper 2]
  have h₃ : 2*a.re-1 ≤ 34*(-a.im)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith [h.outer,pow_le_pow_left₀ zero_le_one h.lower 2]
  rw [g.vertical]
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₂ hs.le,mul_le_mul_of_nonneg_right h₃ hs.le]

theorem data (h : Measure a P) (hp : threshold ≤ P) (hc : param a ∈ mandelbrotSet) :
    Data a (seriesAt (param a)) (-a.im) (1/5) 34 speed := by
  obtain ⟨g,hh,hl,hu⟩ := facts h hp
  have hr := radius_pos
  refine ⟨⟨g,hr.le,hl,hu,by norm_num,by unfold speed;positivity,?_,?_⟩,hh,hc,
    (chosen_chart hc).toExternalSeries⟩
  · unfold speed
    apply le_of_eq
    field_simp
  have he : 0 < P := by linarith [large]
  apply le_of_mul_le_mul_left _ he
  unfold threshold at hp
  linarith [mul_le_mul_of_nonneg_right h.upper (sq_nonneg (ZeroRayTurns.radius+1))]

end LeanLibrary.FirstPhaseGeometry
