module

public import LeanLibrary.ComplexDynamics.LimbSheets.Result

/-! Transferring a bound from an interior multiplier to the whole open disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InnerMultiplier

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.SatelliteSector
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.RotationTree LeanLibrary.SchlichtReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- A relative estimate holds with respect to *any* omitted value.
Only interior univalence is required. -/
def loss (w : ℂ) : ℝ := 1+14*(‖w‖/(1-‖w‖)^2)

theorem loss_pos (w : ℂ) : 0 < loss w := by unfold loss;positivity

theorem relative (ha : AnalyticOnNhd ℂ H disk) (hi : InjOn H disk)
    (hd : deriv H 0 ≠ 0) (ho : ∀ x ∈ disk, H x ≠ c) (hw : w ∈ disk) :
    ‖H w-c‖ ≤ loss w * ‖H 0-c‖ := by
  let f := fun z => (H z-H 0)/deriv H 0
  have hz : (0:ℂ) ∈ disk := mem_ball_self zero_lt_one
  have hf : IsSchlicht f := by
    refine isSchlicht_iff.mpr ⟨?_,?_,by simp [f],?_⟩
    · exact (ha.differentiableOn.sub_const _).div_const _
    · intro s hs t ht he
      exact hi hs ht (sub_left_inj.mp ((div_left_inj₀ hd).mp he))
    · rw [(((ha _ hz).differentiableAt.hasDerivAt.sub_const (H 0)).div_const (deriv H 0)).deriv]
      exact div_self hd
  have hl : 2/27 < ‖(c-H 0)/deriv H 0‖ := by
    by_contra! h
    obtain ⟨z,hz,he⟩ := small_preimage hf h
    have hh := sub_left_inj.mp ((div_left_inj₀ hd).mp he)
    exact ho _ (mem_ball_zero_iff.mpr (by linarith)) hh
  rw [norm_div,norm_sub_rev,lt_div_iff₀ (norm_pos_iff.mpr hd)] at hl
  have h₀ : ‖deriv H 0‖ ≤ 14*‖H 0-c‖ := by linarith [norm_nonneg (H 0-c)]
  have he := (norm_bounds_of_isSchlicht hf hw).2
  unfold f at he
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hd)] at he
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub (H w) (H 0) c)
  apply le_trans (add_le_add_left (he.trans (mul_le_mul_of_nonneg_left h₀
    (by positivity))) _)
  exact le_of_eq (by unfold loss;ring)

theorem two_points (ha : AnalyticOnNhd ℂ H disk) (hi : InjOn H disk)
    (hd : deriv H 0 ≠ 0) (ho : ∀ x ∈ disk, H x ≠ c) (hu : u ∈ disk) (hw : w ∈ disk) :
    ‖H w-c‖ ≤ loss w * (loss u * ‖H u-c‖) := by
  have hz : (0:ℂ) ∈ disk := mem_ball_self zero_lt_one
  let g := fun z => (H z-c)⁻¹
  have hg : AnalyticOnNhd ℂ g disk := fun z h =>
    ((ha z h).sub analyticAt_const).inv (sub_ne_zero.mpr (ho z h))
  have hj : InjOn g disk := fun _ hx _ hy he => hi hx hy (sub_left_inj.mp (inv_inj.mp he))
  have hn : deriv g 0 ≠ 0 := by
    have hv := sub_ne_zero.mpr (ho 0 hz)
    change deriv (fun z => H z-c)⁻¹ 0 ≠ 0
    rw [(((ha _ hz).differentiableAt.hasDerivAt.sub_const c).inv hv).deriv]
    exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hv)
  have he := relative hg hj hn (c := 0)
    (fun z hz => inv_ne_zero (sub_ne_zero.mpr (ho z hz))) hu
  simp only [sub_zero,g,norm_inv] at he
  apply (relative ha hi hd ho hw).trans
  apply mul_le_mul_of_nonneg_left _ (loss_pos w).le
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (ho 0 hz))
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (ho u hu))
  field_simp at he
  linarith

end LeanLibrary.InnerMultiplier
