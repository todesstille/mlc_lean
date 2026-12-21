module

public import LeanLibrary.ComplexDynamics.PeriodicDirections.Positive
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Count
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Root
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Norm
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Criterion
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Compose
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Forward
public import LeanLibrary.ComplexDynamics.PeriodicDirections.Injective

public section
noncomputable section

namespace LeanLibrary.PeriodicDirections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait

variable {p k : ℕ} {u v : ℂ}

theorem mem_directions (hp : 0 < p) : u ∈ directions p ↔ periodicDirection p u := by
  have hn := count_positive hp
  rw [root_direction hn]
  constructor
  · intro he
    have hu := root_unit_norm hn he
    exact ⟨hu,(power_direction hu).mpr he⟩
  · intro hu
    exact (power_direction hu.1).mp hu.2

theorem count_directions (hp : 0 < p) : (directions p).card = 2^p - 1 :=
  directions_card (count_positive hp)

theorem direction_permutation (hp : 0 < p) (hk : k ≤ p) :
    BijOn (squareIter k) (↑(directions p) : Set ℂ) (↑(directions p) : Set ℂ) := by
  refine ⟨fun _ h => (mem_directions hp).mpr
    (iterated_direction ((mem_directions hp).mp h) k),?_,?_⟩
  · intro a ha b hb he
    exact power_injective hk ((mem_directions hp).mp ha) ((mem_directions hp).mp hb)
      (fun z => power_add z _ _) he
  · intro z hz
    have hv := (mem_directions hp).mp hz
    refine ⟨squareIter (p-k) z,(mem_directions hp).mpr (iterated_direction hv _),?_⟩
    rw [← power_add,Nat.add_sub_of_le hk,hv.2]

end LeanLibrary.PeriodicDirections
