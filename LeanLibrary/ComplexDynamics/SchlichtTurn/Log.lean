module

public import LeanLibrary.ComplexDynamics.MarkedSheetEstimate.Result

/-! A quantitative one-turn estimate by a logarithm of the divided difference. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtTurn

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds LeanLibrary.RegularPullbacks
variable {x y z a b : ℂ} {B H : ℂ → ℂ} {F : ℝ → ℂ} {X Y R r : ℝ}

theorem difference (B : ℂ → ℂ) (z : ℂ) : z * dslope B 0 z = B z - B 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope B 0 z

theorem log_slope (h : Disk B 0 R) :
    ∃ H, ContinuousOn H (ball 0 R) ∧ ∀ z ∈ ball (0:ℂ) R, Complex.exp (H z) = dslope B 0 z := by
  have h₀ : (0:ℂ) ∈ ball 0 R := mem_ball_self h.pos
  have hn : ∀ z ∈ ball (0:ℂ) R, dslope B 0 z ≠ 0 := by
    intro z hz
    by_cases he : z = 0
    · rw [he,dslope_same]
      exact h.regular h₀
    intro hd
    have hh := difference B z
    rw [hd,mul_zero] at hh
    exact he (h.injective hz h₀ (sub_eq_zero.mp hh.symm))
  obtain ⟨H,hH,_,he⟩ := pointed_log isOpen_ball ((convex_ball (0:ℂ) R).isSimplyConnected ⟨_,h₀⟩)
    (h.analytic.dslope _) hn h₀ (Complex.exp_log (hn _ h₀))
  exact ⟨H,hH.continuousOn,he⟩

/-- Part of the source disk whose image is closer to B(x) than B(0) is. -/
def near (B : ℂ → ℂ) (R : ℝ) (x : ℂ) :=
  ball (0:ℂ) R ∩ B ⁻¹' ball (B x) (dist (B 0) (B x))

theorem log_near (h : Disk B 0 R) :
    ∃ H, ContinuousOn H (near B R x) ∧ ∀ z ∈ near B R x, Complex.exp (H z) = z := by
  obtain ⟨D,hD,he⟩ := log_slope h
  let d := B x - B 0
  let W := fun z => (B z - B 0)/d
  have hs : near B R x ⊆ ball (0:ℂ) R := inter_subset_left
  have hw : ∀ z ∈ near B R x, W z ∈ slitPlane := by
    intro z hz
    have hd : dist (B z) (B x) < ‖d‖ := by
      rw [← dist_eq_norm,dist_comm (B x)]
      exact hz.2
    have hn := norm_pos_iff.mp ((dist_nonneg (x := B z) (y := B x)).trans_lt hd)
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,show W z-1 = (B z-B x)/d by
      unfold W;rw [div_sub_one hn];congr 1;unfold d;ring,
      norm_div,div_lt_one (norm_pos_iff.mpr hn),← dist_eq_norm]
    exact hd
  refine ⟨fun z => Complex.log (W z) + Complex.log d - D z,
    ((((h.analytic.continuousOn.mono hs).sub continuousOn_const).div_const d).clog hw).add
      continuousOn_const |>.sub (hD.mono hs),?_⟩
  intro z hz
  have hn : d ≠ 0 := sub_ne_zero.mpr fun hh => by
    have hd : dist (B z) (B x) < dist (B 0) (B x) := hz.2
    rw [hh,dist_self] at hd
    exact dist_nonneg.not_gt hd
  rw [Complex.exp_sub,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hw _ hz)),
    Complex.exp_log hn,show W z = (B z-B 0)/d from rfl,div_mul_cancel₀ _ hn,
    div_eq_iff (Complex.exp_ne_zero _),he _ (hs hz),difference B]

end LeanLibrary.SchlichtTurn
