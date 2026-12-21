module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Defs

public section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

theorem lift_with_initial {q : unitInterval × puncturedPlane → ℂ} {B : puncturedPlane → ℂ} (hc : Continuous q)
    (hn : ∀ p, q p ≠ 0) (hb : Continuous B) (h0 : ∀ w, Complex.exp (B w) = q (0,w)) :
    ∃ L : unitInterval × puncturedPlane → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = q p := by
  -- BEGIN PROOF
  let E : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let Q : C(unitInterval × puncturedPlane, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨q p, hn p⟩, hc.subtype_mk hn⟩
  let f : C(puncturedPlane, ℂ) := ⟨B, hb⟩
  have hstart (w : puncturedPlane) : Q (0, w) = E (f w) :=
    Subtype.ext (h0 w).symm
  have hcov : IsCoveringMap E := Complex.isCoveringMap_exp
  let L := hcov.liftHomotopy Q f hstart
  refine ⟨L, L.continuous, fun p ↦ ?_⟩
  exact congrArg Subtype.val (congrFun (hcov.liftHomotopy_lifts Q f hstart) p)
  -- END PROOF

end LeanLibrary.PositiveOrientation
