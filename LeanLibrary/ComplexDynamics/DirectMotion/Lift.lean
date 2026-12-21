module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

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

theorem lift_path_family {q : unitInterval × puncturedPlane → ℂ} (hc : Continuous q)
    (hn : ∀ p, q p ≠ 0) (h0 : ∀ w, q (0,w) = 1) :
    ∃ L : unitInterval × puncturedPlane → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = q p := by
  -- BEGIN PROOF
  let E : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let Q : C(unitInterval × puncturedPlane, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨q p, hn p⟩, hc.subtype_mk hn⟩
  let f : C(puncturedPlane, ℂ) := ⟨fun _ ↦ 0, continuous_const⟩
  have hstart (w : puncturedPlane) : Q (0, w) = E (f w) := by
    apply Subtype.ext
    change q (0, w) = Complex.exp 0
    rw [h0, Complex.exp_zero]
  have hcov : IsCoveringMap E := Complex.isCoveringMap_exp
  let L := hcov.liftHomotopy Q f hstart
  refine ⟨L, L.continuous, fun p ↦ ?_⟩
  exact congrArg Subtype.val (congrFun (hcov.liftHomotopy_lifts Q f hstart) p)
  -- END PROOF

end LeanLibrary.DirectMotion
