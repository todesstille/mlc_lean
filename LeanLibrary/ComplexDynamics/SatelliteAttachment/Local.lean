module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem local_component {p : ℕ} {l : ℂ} {F : ℂ → ℂ} {r : ℝ}
    (hc : ContinuousOn F (ball l r)) (hm : MapsTo F (ball l r ∩ disk) (locus p))
    (hne : (ball l r ∩ disk).Nonempty) :
    ∃ a ∈ locus p, MapsTo F (ball l r ∩ disk) (region p a) := by
  -- BEGIN PROOF
  obtain ⟨u, hu⟩ := hne
  have ha := hm hu
  exact ⟨F u, ha, slice_component hc hm ⟨u, hu, mem_connectedComponentIn ha⟩⟩
  -- END PROOF

end LeanLibrary.SatelliteAttachment
