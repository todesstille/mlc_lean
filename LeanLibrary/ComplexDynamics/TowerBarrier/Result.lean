module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Outside
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Result. -/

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

def inner (ξ η : ℝ) (c : ℂ) := mandelbrotSet ∩ openWake ξ η c
def outer (ξ η : ℝ) (c : ℂ) := mandelbrotSet \ closedWake ξ η c

theorem inner_eq (hw : WakeData ξ η k c) (hx : x ∈ inner ξ η c) :
    connectedComponentIn (mandelbrotSet \ {c}) x = inner ξ η c := by
  have hs : inner ξ η c ⊆ mandelbrotSet \ {c} := fun z hz =>
    ⟨hz.1,fun h => root_excluded hw ((show z = c from h) ▸ hz.2)⟩
  have hh := (connectedComponentIn_subset (mandelbrotSet \ {c}) x)
  exact Subset.antisymm (subset_inter (hh.trans sdiff_subset)
    (connected_side (wake_open hw) (root_in_plane hw) isPreconnected_connectedComponentIn
      (hh.trans sdiff_subset) (fun h => (hh h).2 rfl) ⟨x,mem_connectedComponentIn (hs hx),hx.2⟩))
    ((inside_connected hw).2.subset_connectedComponentIn hx hs)

theorem outer_eq (hw : WakeData ξ η k c) (h : AtMostTwo (mandelbrotSet \ {c}))
    (hx : x ∈ outer ξ η c) :
    connectedComponentIn (mandelbrotSet \ {c}) x = outer ξ η c := by
  have hs : outer ξ η c ⊆ mandelbrotSet \ {c} := by
    intro z hz
    refine ⟨hz.1,fun h => hz.2 ?_⟩
    rw [wake_formula hw];exact Or.inl h
  refine Subset.antisymm ?_ ((outside_connected hw h).2.subset_connectedComponentIn hx hs)
  intro z hz
  have hm := connectedComponentIn_subset _ _ hz
  refine ⟨hm.1,fun he => ?_⟩
  rw [wake_formula hw] at he
  have ht := (connectedComponentIn_eq hz).trans (inner_eq hw (he.resolve_left hm.2))
  exact hx.2 ⟨hx.1,subset_closure (ht.subset (mem_connectedComponentIn (hs hx))).2⟩

theorem sides (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i) (n : ℕ) :
    let a := (E n).a
    let b := (E n).b
    let c := roots n
    IsConnected (inner a b c) ∧ IsConnected (outer a b c) ∧
      (∀ x ∈ inner a b c, connectedComponentIn (mandelbrotSet \ {c}) x = inner a b c) ∧
      (∀ x ∈ outer a b c, connectedComponentIn (mandelbrotSet \ {c}) x = outer a b c) ∧
      Disjoint (openWake a b c) (closure (mH n)) := by
  have hw := (E n).data.wake
  have hh := satellite_two h.2 h.1 E n
  exact ⟨inside_connected hw,outside_connected hw hh,fun _ => inner_eq hw,
    fun _ => outer_eq hw hh,parent_excluded h.2 h.1 E n⟩

end LeanLibrary.TowerBarrier
