module

public import LeanLibrary.ComplexDynamics.TransitGreen.Envelope

/-! TransitGreen — Strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitGreen

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

theorem reduce (z : ℂ) : ∃ w : ℂ, w.re ∈ Icc (0:ℝ) 1 ∧ w.im = z.im ∧
    envelope w = envelope z := by
  refine ⟨z - (⌊z.re⌋:ℂ),?_,by simp,?_⟩
  · rw [sub_re,intCast_re]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  simpa using periodic.sub_zsmul_eq (x := z) ⌊z.re⌋

theorem upper (B : ℝ) :
    ∃ C > (0:ℝ), ∀ z : ℂ, |z.im| ≤ B → envelope z < C := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) (B+1)).image
    continuous_envelope).bddAbove
  refine ⟨max 1 (C+1),lt_max_of_lt_left one_pos,?_⟩
  intro z hz
  obtain ⟨w,hw,hi,he⟩ := reduce z
  have hh : w ∈ closedBall (0:ℂ) (B+1) := by
    refine mem_closedBall_zero_iff.mpr ((norm_le_abs_re_add_abs_im _).trans ?_)
    rw [hi,abs_of_nonneg hw.1]
    linarith [hw.2]
  rw [← he]
  exact lt_max_of_lt_right ((hC (mem_image_of_mem _ hh)).trans_lt (lt_add_one _))

theorem lower :
    ∃ δ > 0, ∃ d > (0:ℝ), ∀ z : ℂ, |z.im + Real.pi| ≤ δ → d < envelope z := by
  let f : ℝ → ℂ := fun t => t + base
  let S := f '' Icc (0:ℝ) 1
  have hc : IsCompact S := isCompact_Icc.image (continuous_ofReal.add continuous_const)
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn
    (Nonempty.image f (nonempty_Icc.mpr zero_le_one)) continuous_envelope.continuousOn
  have hi : w.im = -Real.pi := by
    obtain ⟨u,_,rfl⟩ := hw
    simp [f,on_real_line]
  have hp : 0 < envelope w :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (positive_line hi)
  obtain ⟨r,hr,hu⟩ := hc.exists_thickening_subset_open
    (isOpen_lt continuous_const continuous_envelope)
    (show S ⊆ {v | envelope w/2 < envelope v} from fun v hv =>
      (half_lt_self hp).trans_le (hm hv))
  refine ⟨r/2,by positivity,envelope w/2,by positivity,?_⟩
  intro z hz
  obtain ⟨v,hv,hv',he⟩ := reduce z
  rw [← he]
  apply hu
  refine mem_thickening_iff.mpr ⟨f v.re,mem_image_of_mem _ hv,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  have he' : base.re = 0 := by simp [base,kappa]
  simp only [f,sub_re,add_re,ofReal_re,he',add_zero,sub_self,abs_zero,zero_add,sub_im,
    add_im,ofReal_im,on_real_line,hv',sub_neg_eq_add]
  linarith

end LeanLibrary.TransitGreen
