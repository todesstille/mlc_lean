module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Root
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Inside. -/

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

variable {R : Root}

theorem wake_join (hw : WakeData ξ η k R.point) (hy : y ∈ R.locus \ {R.point})
    (hx : x ∈ mandelbrotSet ∩ openWake ξ η R.point) :
    x ∈ connectedComponentIn (mandelbrotSet ∩ openWake ξ η R.point) y := by
  have hc := (punctured_copy R).2.subset_connectedComponentIn hy (punctured_side hw)
  have hn : x ≠ R.point := fun h => root_excluded hw (h ▸ hx.2)
  by_cases hh : x ∈ R.locus
  · exact hc ⟨hh,hn⟩
  obtain ⟨d,_,V,hk⟩ := decoration R hx.1 hh
  have hne : (R.onM d:ℂ) ≠ R.point := by
    intro he
    rw [he] at hk
    exact root_piece_outside hw hk hx.2
  have ht := hk.joint.symm.subset (mem_singleton _)
  have hm : R.point ∈ R.locus := (R.locus_eq hw).symm.subset (return_locus_compact hw).2.2
  have he : R.point ∉ V := fun hv => hne (Eq.symm (show R.point = (R.onM d:ℂ) from
    hk.joint.subset ⟨hv,hm⟩))
  have hs := connected_side (wake_open hw) (root_in_plane hw) hk.connected.2 hk.subset he
    ⟨x,hk.contains,hx.2⟩
  rw [connectedComponentIn_eq (hc ⟨ht.2,hne⟩)]
  exact hk.connected.2.subset_connectedComponentIn ht.1 (subset_inter hk.subset hs) hk.contains

/-- Connectivity on the open side of every parabolic wake, including all
parameters outside the tuned copy. -/
theorem inside_connected (hw : WakeData ξ η k c) :
    IsConnected (mandelbrotSet ∩ openWake ξ η c) := by
  let R : Root := ⟨c,k+1,(root_portrait hw).1⟩
  obtain ⟨y,hy⟩ := (punctured_copy R).nonempty
  have hm := punctured_side (R := R) hw hy
  refine ⟨⟨y,hm⟩,?_⟩
  have he : mandelbrotSet ∩ openWake ξ η c =
      connectedComponentIn (mandelbrotSet ∩ openWake ξ η c) y :=
    Subset.antisymm (fun _ hx => wake_join hw hy hx) (connectedComponentIn_subset _ _)
  rw [he]
  exact isPreconnected_connectedComponentIn

end LeanLibrary.TowerBarrier
