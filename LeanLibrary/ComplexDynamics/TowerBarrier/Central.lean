module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Transport
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Central. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TowerBarrier

open LeanLibrary.TraceBarrier LeanLibrary.ChildInWake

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

open LeanLibrary.Schleicher LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.HyperbolicComponents
open LeanLibrary.PeriodicParameterPair LeanLibrary.ParabolicRoots LeanLibrary.ReturnLocus
open LeanLibrary.GapParameters LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.CharacteristicGap LeanLibrary.ParabolicAccessPeriod LeanLibrary.TwoWakeSides

theorem central_two (hw : WakeData ξ η k w) (hr : IsRoot (k+1) V w)
    (hc : c ∈ closure V) (hne : c ≠ w) (hp : Parabolic n c) :
    AtMostTwo (mandelbrotSet \ {c}) := by
  let R : Root := ⟨w,k+1,hr.2.2⟩
  have hw' : WakeData ξ η k R.point := hw
  obtain ⟨T,he⟩ := central_tuning hw hr (root_portrait hw).2.choose_spec
  let b := T.symm ⟨c,hc⟩
  have hs : StraightensTo ξ η k w c b := (he ⟨_,hc⟩ _).mpr rfl
  have hf := hs.frontier_target hw (root_enters_frontier hp)
  let d : mandelbrotSet := ⟨b,isClosed_mandelbrotSet.frontier_subset hf⟩
  have hi : (R.onM d:ℂ) = c := (R.onM_iff d c).mpr ((R.wake_action hw').mpr hs)
  have ht := image_two R d (cardioid_two b.2 hf)
  rw [hi] at ht
  apply off_tips R _ _ ht
  · rw [← R.range_onM]
    exact ⟨d,hi⟩
  exact fun h => (tunedTips_class R h hne).2.2 n hp

variable {period : ℕ → ℕ}

theorem satellite_two (h : SatelliteChain period mH ang roots)
    (hs : mH 0 = mainCardioid) (E : ∀ i, LevelSector period mH ang roots i)
    (n : ℕ) : AtMostTwo (mandelbrotSet \ {roots n}) := by
  have hp := (E n).data.root.2.2
  have hc : roots n ∈ closure (mH n) := (h.attaches n).2.1.1
  cases n with
  | zero =>
    rw [hs] at hc
    exact cardioid_two hc (root_enters_frontier hp)
  | succ i =>
    have hn : roots (i+1) ≠ roots i := fun e => Nat.succ_ne_self i
      (separate_roots E (all_strict h (all_positive h)) e)
    exact central_two (E i).data.wake (E i).data.root hc hn hp

end LeanLibrary.TowerBarrier
