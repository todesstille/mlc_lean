module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Angle
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.First
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Rational
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Dense
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Image
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Attachment
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Inclusion
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.DenseImage
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Component
public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Neutral

public section
noncomputable section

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

variable {p : ℕ} {a c l : ℂ} {H : Set ℂ}

theorem rotation_dense (hl : ‖l‖ = 1) : l ∈ closure rotations := by
  obtain ⟨t,rfl⟩ := angle_exists hl
  exact extend_rational (rational_limit one_limit) t

theorem dense_contacts (h : IsComponent p H) : closure (contacts p H) = frontier H := by
  have hp := positive h
  have hc := contacts_boundary h
  refine Set.Subset.antisymm (closure_minimal (fun c hm => (hc hm).1) isClosed_frontier) ?_
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨F,hF⟩ := extension hp ha
  exact frontier_contacts hF
    (fun _ hl => closed_rotations hF.analytic.continuousOn hl (rotation_dense hl))
    (fun _ hl => root_contact hp ha hF hl)

theorem frontier_subset (h : IsComponent p H) : frontier H ⊆ frontier mandelbrotSet := by
  rw [← dense_contacts h]
  exact closure_minimal (fun _ hm => (contacts_boundary h hm).2) isClosed_frontier

theorem interior_component (ha : a ∈ locus p) :
    region p a = connectedComponentIn (interior mandelbrotSet) a :=
  component_inside ha (frontier_subset (p := p) (H := region p a) ⟨a,ha,rfl⟩)

theorem neutral_boundary (hp : 0 < p) (hl : ‖l‖ = 1) (he : Realizes p c l) :
    c ∈ frontier mandelbrotSet :=
  neutral_on_boundary hp hl he (fun _ h => frontier_subset h)

/-- The converse uses no density assertion about hyperbolic parameters. -/
theorem characterize_component :
    IsComponent p H ↔ ∃ a ∈ locus p, H = connectedComponentIn (interior mandelbrotSet) a := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,interior_component hb⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,(interior_component hb).symm⟩

end LeanLibrary.HyperbolicBoundary
