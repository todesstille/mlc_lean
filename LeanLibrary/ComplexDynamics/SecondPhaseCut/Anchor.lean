module

public import LeanLibrary.ComplexDynamics.SecondPhaseCut.Cross

/-! SecondPhaseCut — Anchor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseCut


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

open LeanLibrary.SecondPhaseBand

open LeanLibrary.DynamicalRays LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SecondAccessCap LeanLibrary.SharpSecondCap
open LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {x σ r ε : ℝ}

theorem anchor (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ r ∈ ({1,(2:ℝ)^q} : Set ℝ),
    let v := direction (x+σ*r*firstAngle (q*m))
    let t := ε*(r/2^(q*m))
    t ≤ top q m ∧ ∀ e : ℂ, (e = 1 ∨ e = -1) →
    scaled q m e (parameterRay v t) ≤ (m:ℝ)/2 → scaled q m e (parameterRay v t) ≤ C := by
  obtain ⟨C,hC,N,hN⟩ := cone_bound ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((MeridianArc.scale 1).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)))
  refine ⟨C,hC,N+K+4,?_⟩
  intro q hq m hm x hx σ hσ r hr v t
  obtain ⟨hr',ha,hb,_⟩ := shift (m := m) (by omega) (by omega) hx hσ hr
  have hr₀ := zero_lt_one.trans_le hr'
  have ht : t ≤ top q m := by
    unfold t
    linarith [mul_le_mul_of_nonneg_right hε' (show 0 ≤ r/(2:ℝ)^(q*m) by positivity),
      show 0 < r/(2:ℝ)^(q*m) by positivity]
  refine ⟨ht,?_⟩
  intro e he hw
  obtain ⟨f,hf,hu⟩ := hN q (by omega) m (by omega) x hx
  have h₁ : ε/2^(q*m) ≤ t := by
    rw [show t = ε*r/2^(q*m) from (mul_div_assoc _ _ _).symm]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le hr') (by positivity)
  have h₂ : |x+σ*r*firstAngle (q*m)-x| ≤ 2/ε*t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    unfold t
    linarith [mul_lt_mul_of_pos_right ha hε]
  have h₃ : scaled q m f (parameterRay v t) ≤ C := hu _ ⟨h₁,ht⟩ _ h₂
  by_cases hh : e = f
  · rwa [hh]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ := zero_lt_one.trans_le hm'
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hf' : ‖f‖ = 1 := by rcases hf with rfl|rfl <;> simp
  have hg : ‖e-f‖ = 2 := by
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> try contradiction
    · rw [sub_neg_eq_add,← two_mul,mul_one];norm_num
    rw [show (-1:ℂ)-1 = -2 by ring];norm_num
  have hl := ((hK q (by omega)).1 (e/m) (f/m)
    (by rw [norm_div,he',Complex.norm_natCast,div_le_one hm₀];exact hm')
    (by rw [norm_div,hf',Complex.norm_natCast,div_le_one hm₀];exact hm')).1
  rw [dist_eq_norm,← sub_div,norm_div,hg,Complex.norm_natCast] at hl
  have hj := dist_triangle_left (plane q (e/m)) (plane q (f/m)) (parameterRay v t)
  have hm₂ := (hK m (by omega)).2
  have hz : (m:ℝ)^2 * (2/(m:ℝ)) = 2 * m := by field_simp
  unfold scaled at hw h₃
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (q:ℝ)^3 * (m:ℝ)^2)]

end LeanLibrary.SecondPhaseCut
