module

public import LeanLibrary.ComplexDynamics.RotationSheets.Wake

/-! A lower limb bound for unbounded heights and block lengths with all digits large. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

theorem period_positive (h : FromMain ang (mH,roots)) (n : ℕ) : 0 < chainPeriod ang n := by
  induction n with
  | zero => exact h.2.start
  | succ n ih => exact Nat.mul_pos ih (ang n).den_pos

/-- In the first rotation plane, at the lift of the tuned root reached by
the successive marked charts, the bounded component containing the child
chart has the stated lower bound. No bound on block length or height. -/
theorem lower_bound :
    ∃ R > 0, ∃ K : ℝ, 2 ≤ K ∧
      ∀ {ang mH roots}, FromMain ang (mH,roots) → ∀ n : ℕ,
        (∀ i ≤ n, Written K (ang i)) →
        let p := chainPeriod ang (n+1)
        ∃ P D, Node p (mH (n+1)) R P ∧ Bounds P R p (n+1) ∧
          param (P 0) = roots n ∧ BoundedLimb (P 0) D ∧
          cap P R ⊆ D ∧ InjOn param (insert (P 0) D) ∧
          R/(4*2^(n+1))/(p:ℝ)^2 ≤ diam D := by
  obtain ⟨R,hR,K,hK,hh⟩ := rotation_charts
  refine ⟨R,hR,K,hK,?_⟩
  intro ang mH roots h n hw p
  obtain ⟨P,d,hd,hr,hc,hm,ht,hl,_⟩ := hh h (n+1) (fun i hi => hw i (Nat.le_of_lt_succ hi))
  have hs := h.2.attaches n
  change RationalAttachments.Step _ _ (mH n) _ (mH (n+1),roots n) at hs
  rw [← hr n rfl] at hs
  obtain ⟨D,hD,hi,hj⟩ := satellite_limb (period_positive h n) (h.2.large n) hs hc ht hm
  exact ⟨P,D,d,hd,hr n rfl,hD,hi,hj,hl.trans (diam_mono hi hD.1)⟩

end LeanLibrary.RotationSheets
