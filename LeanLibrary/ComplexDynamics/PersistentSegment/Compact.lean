module

public import LeanLibrary.ComplexDynamics.PersistentSegment.Defs

public section

namespace LeanLibrary.PersistentSegment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay

theorem segment_compact {u c : ℂ} {s D : ℝ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hs : 0 < s) :
    IsCompact (dynRay (seriesAt c) u '' Icc s (D*s)) := by
  -- BEGIN PROOF
  exact isCompact_Icc.image_of_continuousOn
    ((ray_data (chosen_chart hc).toExternalSeries hu).1.mono (fun _ ht => hs.trans_le ht.1))
  -- END PROOF

end LeanLibrary.PersistentSegment
