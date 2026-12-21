module

public import LeanLibrary.ComplexDynamics.AdjacentArms.Result

/-! Absolute cusp gain for every satellite chain and all primary numerators. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryCascade

open Complex Function Set Filter Metric Topology

open LeanLibrary.LiftedFamily LeanLibrary.SatelliteTower LeanLibrary.RationalSatelliteChains
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.LogarithmicRotation
open LeanLibrary.HyperbolicComponents LeanLibrary.BottomCut LeanLibrary.RotationSheets
open LeanLibrary.LimbParameterTransfer LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.HighTypeLimb LeanLibrary.FiniteLimbScale
variable {θ : ℚ} {n M : ℕ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}

/-- The factor |θ| depends only on the primary angle. It does not
require controlling its reduced denominator in terms of its size. -/
theorem first_speed :
    ∃ B > (0:ℝ), ∀ θ : ℚ, 1 < θ.den → ∀ {α β p}, WakeData α β p (param (θ:ℂ)) →
      ∀ z, param z ∈ closedWake α β (param (θ:ℂ)) → ‖turn z-1‖ ≤ B*‖(θ:ℂ)‖ := by
  obtain ⟨C,hC,h⟩ := AdjacentArms.rational
  refine ⟨36*(C+1),by positivity,?_⟩
  intro θ hd α β p hw z hz
  have he := turn_external hw hz
  rcases le_total 1 ‖(θ:ℂ)‖ with hn|hn
  · have hh := norm_sub_le (turn z) 1
    rw [norm_one] at hh
    nlinarith [external he]
  have hc : param (θ:ℂ) ∈ closure mainCardioid := by
    rw [← Tuning.closed_cardioid_image]
    refine ⟨turn (θ:ℂ),?_,rfl⟩
    rw [BoundaryExtension.closedDisk,mem_closedBall_zero_iff]
    simp [turn,kappa,Complex.norm_exp]
  have ht := cardioid_two hc (Tuning.vertex_frontier hw)
  obtain ⟨_,D,hD,_,hu,hv,_⟩ := classify hw ht
  have hi := (LimbParameterTransfer.image hw ht hD).2
  rw [← hi] at hz
  obtain ⟨w,hw',he'⟩ := hz
  rw [same_size he'.symm]
  have hg := h _ hd _ rfl D hD
  rw [← sq_abs,← Complex.norm_ratCast] at hg
  have hh' : dist w (θ:ℂ) ≤ diam D :=
    (dist_le_diam_of_mem hD.1.closure ((insert_subset hu subset_closure) hw') hu).trans_eq
      (diam_closure _)
  have hg' := mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hn
    (by norm_num : (2:ℕ) ≠ 0)) hC.le
  have hm := dist_triangle w (θ:ℂ) 0
  rw [dist_zero_right,dist_zero_right] at hm
  have hj := exponential (y := 0) (external (x := w) (he'.symm ▸ he)) (by norm_num [turn])
  rw [show turn 0 = 1 by simp [turn],dist_zero_right] at hj
  linarith

theorem all_levels :
    ∃ K > (0:ℝ), ∀ {ang mH roots}, FromMain ang (mH,roots) →
    ∀ E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i, ∀ n y, param y = roots n →
    ∀ D, BoundedLimb y D → diam (sectorBody E n) ≤ K * ‖(ang 0:ℂ)‖ * diam D := by
  obtain ⟨B,hB,hb⟩ := first_speed
  refine ⟨18*B,by positivity,?_⟩
  intro ang mH roots h E n y hy D hD
  have ha : Prefix ang mH roots (0+1) := ⟨h.1,fun i _ => h.2.attaches i⟩
  have hr := SignedPrimarySize.root ha
  have hw := (E 0).data.wake
  have hu (z) (hz : param z ∈ sectorBody E n) : ‖turn z-1‖ ≤ B*‖(ang 0:ℂ)‖ := by
    have hc : param z ∈ sectorBody E 0 := by
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · exact hz
      exact inner_closed hw (deeper_body h.2 E hn hz)
    unfold sectorBody at hc
    rw [hr] at hw hc
    exact hb _ (h.2.large 0) hw _ hc
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx z hz
  obtain ⟨u,v,hu',hv',he,hf,hg⟩ := chord h E hy hD hx hz
  subst x z
  rw [mul_assoc (18:ℝ)]
  exact (speed_bound he hf (hu _ hx) (hu _ hz)).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))

end LeanLibrary.PrimaryCascade
