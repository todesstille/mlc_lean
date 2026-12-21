module

public import LeanLibrary.ComplexDynamics.HighTypeLimb.Prefix

/-! Finite signed chains in the rotation plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTypeLimb

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The lower estimate is uniform over all finite heights and digit lengths. -/
theorem high_type_lower : ∃ M : ℕ, 2 ≤ M ∧ ∃ C : ℝ, 1 < C ∧
    ∀ {ang mH roots n}, Prefix ang mH roots (n+1) → (∀ i ≤ n, HT M (ang i)) →
      ∀ y, param y = roots n →
        ∃ D, BoundedLimb y D ∧ InjOn param (insert y D) ∧
          (param '' D ∩ mH (n+1)).Nonempty ∧
          C⁻¹ / 2^(n+1) / (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) < diam D := by
  obtain ⟨c,hc,K,hK,hh⟩ := all_lifts
  obtain ⟨M,hM⟩ := exists_nat_gt K
  refine ⟨M,by exact_mod_cast hK.trans hM.le,c⁻¹+2,by linarith [inv_pos.mpr hc],?_⟩
  intro ang mH roots n h ht y hy
  have hw (i) (hi : i ≤ n) := written (ht i hi) hM
  have hq (i) (hi : i < n+1) : 1 < (ang i).den := by
    obtain ⟨m,L,hL,he⟩ := hw i (Nat.le_of_lt_succ hi)
    rw [← he]
    exact BlockFraction.order (fun _ hx => hK.trans (hL _ hx).le)
  obtain ⟨H,z,hf,he,hr⟩ := h.complete hq
  obtain ⟨D,hD,hi,hu,hl⟩ := hh hf n (fun i hi => by
    rw [same_angle (by omega)];exact hw i hi) y (by rw [hr n (by omega)]; exact hy)
  rw [he] at hu
  have hp := period_positive hf (n+1)
  rw [same_period le_rfl] at hl hp
  refine ⟨D,hD,hi,hu,?_⟩
  rw [den_product]
  apply lt_of_lt_of_le _ hl
  have hp' : 0 < (chainPeriod ang (n+1):ℝ) := by exact_mod_cast hp
  apply div_lt_div_of_pos_right _ (by positivity)
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [inv_lt_comm₀ (by positivity) hc]
  linarith

end LeanLibrary.HighTypeLimb
