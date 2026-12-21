module

public import LeanLibrary.ComplexDynamics.ReturnMembership.Defs

public section

namespace LeanLibrary.ReturnMembership

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree
open LeanLibrary.MovingReturnBoundary
open LeanLibrary.SectorExterior LeanLibrary.ParameterRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ExteriorWitness
open LeanLibrary.SectorCoordinates
open LeanLibrary.WindowTransport
open LeanLibrary.ReturnBoundary LeanLibrary.ProperComponent
open LeanLibrary.DiskRadical

theorem single_return_piece {c x y v w : ℂ} {a b : ℝ} {m : ℕ} {U V : Set ℂ}
    (h : MarkedReturn c a b m x y U) (k : MarkedReturn c a b m v w V) :
    U = V := by
  -- BEGIN PROOF
  have he : v = x := landing_unique k.gap.landing.left.landing h.gap.landing.left.landing
  subst v
  let δ := (b - a) / (2 : ℝ)^(m + 1)
  have hd : 0 < δ := div_pos (sub_pos.mpr h.gap.lower) (by positivity)
  let z := angularChart (seriesAt c) (a + δ / 2, 1)
  have hz : z ∈ twoWindows (seriesAt c) a b δ := by
    exact Or.inl ⟨(a + δ / 2, 1), ⟨⟨by linarith, by linarith⟩, zero_lt_one⟩, rfl⟩
  have hu : z ∈ U ∩ outside c := by rw [h.piece.windows]; exact hz
  have hv : z ∈ V ∩ outside c := by rw [k.piece.windows]; exact hz
  exact (return_component h.piece.degree hu.1).symm.trans (return_component k.piece.degree hv.1)
  -- END PROOF

end LeanLibrary.ReturnMembership
