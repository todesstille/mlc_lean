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

theorem unit_fraction_order {d : ℕ} (hd : 2 ≤ d) : IsPrimitiveRoot (rotation (1 / (d : ℚ))) d := by
  -- BEGIN PROOF
  simpa only [rotation, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_one_div] using
    Complex.isPrimitiveRoot_exp d (by omega)
  -- END PROOF

end LeanLibrary.RationalAttachments
