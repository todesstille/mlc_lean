module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem angle_order (θ : ℚ) : IsPrimitiveRoot (rotation θ) θ.den := by
  -- BEGIN PROOF
  exact Complex.isPrimitiveRoot_exp_rat θ
  -- END PROOF

end LeanLibrary.RationalAttachments
