module

public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Defs

public section

namespace LeanLibrary.BoundaryLogDescent

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog

theorem factor_continuous {S : Set Angle} {p : Angle → ℂ} {L : ℂ → ℂ}
    (hk : IsCompact S) (hp : ContinuousOn p S) (hf : ContinuousOn (L ∘ p) S) :
    ContinuousOn L (p '' S) := by
  -- BEGIN PROOF
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let q : S → p '' S := fun u => ⟨p u, mem_image_of_mem p u.property⟩
  have hq : Continuous q := hp.domRestrict.subtype_mk _
  have hsurj : Surjective q := by
    rintro ⟨z, hz⟩
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨⟨u, hu⟩, rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact ((Topology.IsQuotientMap.of_surjective_continuous hsurj hq).continuous_iff).mpr
    hf.domRestrict
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
