module

public import LeanLibrary.ComplexDynamics.LimbSheets.Classify

/-! LimbSheets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbSheets

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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


open LeanLibrary.MandelbrotConnected LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake
variable {α₁ β₁ : ℝ}

theorem unique_satellite (h : FromMain ang (mH,roots)) (n : ℕ) (hx : param x = roots n) :
    ∃! D, BoundedLimb x D := by
  obtain ⟨E⟩ := tower_exists h.2
  have hw := (E n).data.wake
  have ht := satellite_two h.2 h.1 E n
  dsimp only at hw ht
  rw [← hx] at hw ht
  obtain ⟨_,D,hD,hu,_⟩ := classify hw ht
  exact ⟨D,hD,hu⟩

theorem finite_unique (h : HighTypeLimb.Prefix ang mH roots (n+1))
    (hq : ∀ i < n+1, 1 < (ang i).den) (hx : param x = roots n) :
    ∃! D, BoundedLimb x D := by
  obtain ⟨H,z,hf,_,hr⟩ := h.complete hq
  exact unique_satellite hf n (hx.trans (hr n (Nat.lt_succ_self _)).symm)

/-- Strict lower estimate on the unique bounded limb for high-type
fractions, with arbitrary length and height. -/
theorem high_type_diameter : ∃ M : ℕ, 2 ≤ M ∧ ∃ C : ℝ, 1 < C ∧
    ∀ {ang mH roots n}, HighTypeLimb.Prefix ang mH roots (n+1) →
      (∀ i ≤ n, HT M (ang i)) → ∀ y, param y = roots n →
        (∃! D, BoundedLimb y D) ∧ ∀ D, BoundedLimb y D →
          C⁻¹ / 2^(n+1) / (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) < diam D := by
  obtain ⟨M,hM,C,hC,hh⟩ := high_type_lower
  refine ⟨M,hM,C,hC,?_⟩
  intro ang mH roots n h ht y hy
  have hq (i) (hi : i < n+1) : 1 < (ang i).den := by
    have hk : (1:ℝ) < M := by exact_mod_cast (show 1 < M from hM)
    obtain ⟨m,L,hL,he⟩ := written (ht i (Nat.le_of_lt_succ hi)) hk
    rw [← he]
    apply BlockFraction.order
    intro t ht
    have hh : (1:ℤ) < |t| := by exact_mod_cast hL t ht
    exact_mod_cast (show (2:ℤ) ≤ |t| by omega)
  have hu := finite_unique h hq hy
  obtain ⟨D,hD,_,_,hl⟩ := hh h ht y hy
  refine ⟨hu,fun B hB => ?_⟩
  rwa [hu.unique hB hD]

end LeanLibrary.LimbSheets
