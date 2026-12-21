module

public import LeanLibrary.ComplexDynamics.ExteriorWitness.Defs

public section

namespace LeanLibrary.ExteriorWitness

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

theorem not_inside {C F : Set ℂ}
    (ho : IsOpen C) (hn : C.Nonempty) (hf : IsPreconnected Fᶜ)
    (hi : frontier C ⊆ F) (hd : Disjoint C F) : Fᶜ ⊆ C := by
  -- BEGIN PROOF
  refine side_enters hf ho (Set.disjoint_left.mpr fun _ hz hfront => hz (hi hfront)) ?_
  obtain ⟨z, hz⟩ := hn
  exact ⟨z, fun hzF => Set.disjoint_left.mp hd hz hzF, hz⟩
  -- END PROOF

end LeanLibrary.ExteriorWitness
