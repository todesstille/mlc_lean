module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Defs

public section

namespace LeanLibrary.HyperbolicBoundary

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods

theorem frontier_contacts {p : ℕ} {a : ℂ} {F : ℂ → ℂ} (h : Extends p a F)
    (hd : ∀ l : ℂ, ‖l‖ = 1 → F l ∈ closure (F '' rotations))
    (hm : MapsTo F rotations (contacts p (region p a))) :
    frontier (region p a) ⊆ closure (contacts p (region p a)) := by
  -- BEGIN PROOF
  rw [← h.circle]
  rintro _ ⟨l, hl, rfl⟩
  exact closure_mono hm.image_subset (hd l (by simpa only [mem_sphere, dist_zero_right] using hl))
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
