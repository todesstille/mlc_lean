module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Prefixes

/-! ReturnAltitude — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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


variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

/-- Simultaneous control of the height in all prefix coordinates.
The constants are independent of the height and all word lengths.
The tail after m need not be of high type. -/
theorem uniform_band :
    ∃ R > 0, ∃ K : ℝ, 2 ≤ K ∧ ∃ B > 0,
    ∀ {ang mH roots}, FromMain ang (mH,roots) →
      ∀ n : ℕ, (∀ i < n, Written K (ang i)) →
      ∃ P, Node (chainPeriod ang n) (mH n) R P ∧ Bounds P R (chainPeriod ang n) n ∧
        ∀ E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i,
          (∀ u ∈ ball (0:ℂ) R, param (P u) ∈ side E n → 0 ≤ u⁻¹.im ∧ u⁻¹.im ≤ B) ∧
          (∀ {L : List ℤ} {m : ℤ} {W : List ℤ}, LargeList K L → Valid W → 2 ≤ |(m:ℝ)| →
            ang n = ratio (L ++ m::W) → (ang n:ℂ) ∈ ball 0 R →
            ∀ z : ℂ, fraction m z ∈ ball (0:ℂ) R → param (P (window L m z)) ∈ side E n →
              -B ≤ z.im ∧ z.im ≤ 0) := by
  obtain ⟨C,_,hh⟩ := setup
  obtain ⟨l,hl⟩ := hh.exists
  obtain ⟨r,K,b₀⟩ := hl 3
  have hr := b₀.regime.1.pos
  refine ⟨targetR r,target_pos hr,K,b₀.large,lossR r,loss_pos hr,?_⟩
  intro ang mH roots h n hw
  obtain ⟨P,d,hi,he⟩ := inward_chart h b₀ hw
  refine ⟨P,d.node,d.bounds,?_⟩
  intro E
  refine ⟨fun _ => reciprocal h E hr d hi he,?_⟩
  intro L m W hl hw hm hθ ht z
  exact window_band h E b₀ d hi he ht hl hw hm hθ

end LeanLibrary.ReturnAltitude
