module

public import LeanLibrary.ComplexDynamics.RoomReturnOrder.Defs

public section

namespace LeanLibrary.RoomReturnOrder

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.AccessInterval
open LeanLibrary.RoomAngles
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections

theorem later_steps {n : ℕ} {u v w : ℂ} {S : ℕ → Set ℂ}
    (hs : ∀ k : ℕ, 0 < k → k < n → ShortSet (S k))
    (hu : ∀ k, squareIter k u ∈ S k) (hv : ∀ k, squareIter k v ∈ S k)
    (hw : ∀ k, squareIter k w ∈ S k)
    (hi : position (squareIter 1 u) (squareIter 1 v) < position (squareIter 1 u) (squareIter 1 w))
    (hn : 0 < n) :
    position (squareIter n u) (squareIter n v) < position (squareIter n u) (squareIter n w) := by
  -- BEGIN PROOF
  have hstep (k : ℕ) (hk : k + 1 ≤ n) :
      position (squareIter (k + 1) u) (squareIter (k + 1) v) <
        position (squareIter (k + 1) u) (squareIter (k + 1) w) := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      have hlt : k + 1 < n := by omega
      simp only [square_succ (k + 1)]
      exact order_on_short (hs (k + 1) (Nat.succ_pos k) hlt)
        (hu _) (hv _) (hw _) (ih hlt.le)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk]
  exact hstep k (by rw [hk])
  -- END PROOF

end LeanLibrary.RoomReturnOrder
