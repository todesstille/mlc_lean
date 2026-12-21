module

public import LeanLibrary.ComplexDynamics.PrimaryCascade.Speed

/-! PrimaryCascade — Result. -/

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

/-- The parameter-plane cubic estimate throughout every primary
sector, with an absolute constant and arbitrary numerator. -/
theorem cubic :
    ∃ B > (0:ℝ), ∀ θ : ℚ, 1 < θ.den → ∀ {α β p}, WakeData α β p (param (θ:ℂ)) →
      diam (closedWake α β (param (θ:ℂ))) ≤ B*‖(θ:ℂ)‖^3 := by
  obtain ⟨B,hB,hb⟩ := first_speed
  obtain ⟨C,hC,h⟩ := AdjacentArms.rational
  refine ⟨18*B*C,by positivity,?_⟩
  intro θ hd α β p hw
  have hc : param (θ:ℂ) ∈ closure mainCardioid := by
    rw [← Tuning.closed_cardioid_image]
    refine ⟨turn (θ:ℂ),?_,rfl⟩
    rw [BoundaryExtension.closedDisk,mem_closedBall_zero_iff]
    simp [turn,kappa,Complex.norm_exp]
  have ht := cardioid_two hc (Tuning.vertex_frontier hw)
  obtain ⟨_,D,hD,_,hu,_⟩ := classify hw ht
  have hi := (LimbParameterTransfer.image hw ht hD).2
  have hh : insert (θ:ℂ) D ⊆ closure D := insert_subset hu subset_closure
  have hg := h _ hd _ rfl D hD
  rw [← sq_abs,← Complex.norm_ratCast] at hg
  rw [← hi]
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hx' := hi ▸ mem_image_of_mem param hx
  have hy' := hi ▸ mem_image_of_mem param hy
  have he := turn_external hw
  have hd' := (dist_le_diam_of_mem hD.1.closure (hh hx) (hh hy)).trans_eq (diam_closure _)
  refine (speed_bound (external (he hx')) (external (he hy'))
    (hb _ hd hw _ hx') (hb _ hd hw _ hy')).trans ?_
  exact (mul_le_mul_of_nonneg_left (hd'.trans hg) (by positivity)).trans_eq (by ring)

/-- No rotation bound at an earlier level is required. -/
theorem single_input (hc : RotationUpper n M) : ParameterBound n M := by
  obtain ⟨K,hK,h⟩ := all_levels
  obtain ⟨ε,hε,C,hC,hc⟩ := hc
  have hq : 0 < C := by linarith
  refine ⟨ε,hε,2*K*C,by positivity,?_⟩
  intro ang mH roots hg E hs ha m L hv he S hS
  have hsub : S ⊆ sectorBody E n := by
    rcases hS with ht|⟨j,hj,ht⟩
    · exact ht
    exact ht.trans (capture hg E hj)
  have hw := (E n).data.wake
  obtain ⟨y,hy⟩ := reaches (roots n) (turn_external hw (vertex_closed hw))
  obtain ⟨D,hD,_⟩ := unique_satellite hg n hy
  have hpre : Prefix ang mH roots (n+1) := ⟨hg.1,fun i _ => hg.2.attaches i⟩
  have hd := hc hpre hs ha _ hy _ hD
  have hu := leading_digit hv
  rw [he] at hu
  rw [den_product]
  refine (diam_mono hsub (closed_wake_continuum hw).1.isBounded).trans
    ((h hg E n y hy D hD).trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu hK.le) hd diam_nonneg
    (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end LeanLibrary.PrimaryCascade
