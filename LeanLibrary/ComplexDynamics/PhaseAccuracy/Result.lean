module

public import LeanLibrary.ComplexDynamics.PhaseAccuracy.Wedge

/-! PhaseAccuracy — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseAccuracy

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.AnalyticMotion

variable {J m : ℕ} {T : ℝ}

theorem estimate (hp : 0 < ε) (hs : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∀ h ∈ baseClass,
    ∀ t : ℂ, t.re ≤ -C → ‖t‖ ≤ T →
    Input h (angle m t) ∧ orbit h (angle m t) m ∈ localDisk ∧
      ‖shot h m t - t‖ ≤ C + ε * ‖t‖ := by
  obtain ⟨C,hC,N,hN⟩ := wedge hp hs
  refine ⟨C+1,by linarith,?_⟩
  intro T
  obtain ⟨d,hd,hd'⟩ := uniform_projection (C+ε*T+T) one_pos
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max d⁻¹ T))] with m hm hm'
  intro h hh t ht ht'
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm'
  have hi : |t.im| ≤ (m:ℝ)-t.re := by linarith [abs_im_le_norm t]
  have ha := (admissible hd hm₁ (by linarith : t.re ≤ 0) hi).1
  obtain ⟨p,hp₀,v,he,hv⟩ := hN m hm h hh t (by linarith) hi
  have hb : ‖v‖ ≤ C+ε*T+T := by linarith [norm_le_norm_sub_add v t,mul_le_mul_of_nonneg_left ht' hp.le]
  have hu := hd' h _ v p (show ‖angle m t‖ < d by simpa [mem_ball] using ha).le hb
  refine ⟨p,hp₀,?_⟩
  rw [shot,he]
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (reciprocal h (tau (angle m t) (fixedPt h (angle m t)) v)) v t]

theorem profile_error (hp : 0 < ε) (hs : ε ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : Ultrafilter ℕ} {d : ℕ → ℕ},
      Tendsto d (L : Filter ℕ) atTop → ∀ t : ℂ, t.re ≤ -C →
      profile L d t ≠ 0 ∧ ‖reciprocal Qzero (profile L d t) - t‖ ≤ C + ε*‖t‖ := by
  obtain ⟨C,hC,h⟩ := estimate hp (by linarith)
  refine ⟨3*C,hC.trans (by linarith),?_⟩
  intro L d hd t ht
  have hh := turn_jet.2.2.continuousAt.tendsto.comp ((angle_zero t).comp hd)
  rw [turn_jet.2.1] at hh
  have hl := (profile_limit hd t).div hh one_ne_zero
  rw [div_one] at hl
  have hm : Tendsto (fun j => orbit Qzero (angle (d j) t) (d j)) (L : Filter ℕ)
      (𝓝 (profile L d t)) := by
    refine hl.congr' (Eventually.of_forall fun j => ?_)
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  have he (N : ℕ) (hn : ‖shot Qzero N t - t‖ ≤ C+ε*‖t‖) :
      ‖-1 - coeff Qzero * orbit Qzero (angle N t) N * t‖ ≤
        ‖coeff Qzero * orbit Qzero (angle N t) N‖*(C+ε*‖t‖) := by
    let x := coeff Qzero * orbit Qzero (angle N t) N
    have hu : x ≠ 0 := by
      intro hx
      change ‖-x⁻¹ - t‖ ≤ _ at hn
      rw [hx,inv_zero,neg_zero,zero_sub,norm_neg] at hn
      linarith [(abs_le.mp (abs_re_le_norm t)).1,mul_le_mul_of_nonneg_right hs (norm_nonneg t)]
    have hv : -1 - x*t = x*(shot Qzero N t-t) := by
      change -1 - x*t = x*(-x⁻¹-t)
      rw [mul_sub,mul_neg,mul_inv_cancel₀ hu]
    change ‖-1-x*t‖ ≤ _
    rw [hv,norm_mul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hb := hm.const_mul (coeff Qzero)
  have hc := le_of_tendsto_of_tendsto
    (((hb.mul_const t).const_sub (-1)).norm)
    (hb.norm.mul_const (C+ε*‖t‖)) ((hd.eventually (h ‖t‖)).mono
      fun _ hh' => he _ (hh' Qzero (Or.inl rfl) t (by linarith) le_rfl).2.2)
  have hv : profile L d t ≠ 0 := by
    intro hz
    simp [hz] at hc;linarith
  refine ⟨hv,?_⟩
  have hn := mul_ne_zero (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl)) hv
  rw [reciprocal,← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn),← norm_mul,mul_sub,mul_neg,
    mul_inv_cancel₀ hn]
  exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))

end LeanLibrary.PhaseAccuracy
