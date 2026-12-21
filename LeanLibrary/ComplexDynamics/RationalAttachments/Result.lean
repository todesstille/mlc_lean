module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Locus
public import LeanLibrary.ComplexDynamics.RationalAttachments.Components
public import LeanLibrary.ComplexDynamics.RationalAttachments.Angle
public import LeanLibrary.ComplexDynamics.RationalAttachments.Linear
public import LeanLibrary.ComplexDynamics.RationalAttachments.Cycle
public import LeanLibrary.ComplexDynamics.RationalAttachments.Construct
public import LeanLibrary.ComplexDynamics.RationalAttachments.Parameter
public import LeanLibrary.ComplexDynamics.RationalAttachments.Child
public import LeanLibrary.ComplexDynamics.RationalAttachments.Denominator
public import LeanLibrary.ComplexDynamics.RationalAttachments.Separation

public section
noncomputable section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

variable {n d : ℕ} {a : ℂ} {H : Set ℂ} {θ : ℚ}

theorem unique_step_of_order (hn : 0 < n) (hd : 1 < d)
    (h : IsHypComponent n H) (ho : IsPrimitiveRoot (rotation θ) d) :
    ∃! x, Step n d H θ x := by
  obtain ⟨b,hb,rfl⟩ := (component_iff (locus_eq n)).mp h
  obtain ⟨F,hF⟩ := extension hn hb
  obtain ⟨S,hS,_⟩ := unique_attachment hn hb hd ho
  obtain ⟨hs,hr⟩ := root_from_attachment hn hF hS
  refine ⟨(S,F (rotation θ)),⟨(component_iff (locus_eq _)).mpr hs,hr⟩,?_⟩
  rintro ⟨T,c⟩ ⟨ht,hc⟩
  have he : F (rotation θ) = c := step_parameter hn hF (unit_root hd ho).1 hc
  have hg := (component_iff (locus_eq _)).mp ht
  have hm : c ∈ closure S := by rw [← he]; exact hr.1.2
  exact Prod.ext (same_child hg hs hc.1.2 hm) he.symm

/-- All rational internal angles of nontrivial order. -/
theorem rational_step (hn : 0 < n) (hd : 1 < θ.den) (h : IsHypComponent n H) :
    ∃! x, Step n θ.den H θ x :=
  unique_step_of_order hn hd h (angle_order θ)

/-- The unit-fraction specialization, in terms of actual quadratic cycles. -/
theorem unique_step : UniqueStep := by
  intro p k hp hk K hK
  exact unique_step_of_order hp hk hK (unit_fraction_order hk)

/-- Even without specifying the period ratio, a larger-period component
at this internal angle must have period n times the reduced denominator. -/
theorem child_period {q : ℕ} {S : Set ℂ} {c : ℂ}
    (h : IsHypComponent n H) (g : IsHypComponent q S) (hlt : n < q)
    (hs : IsSatelliteRoot n H S θ c) : q = n * θ.den :=
  forced_denominator ((component_iff (locus_eq _)).mp h)
    ((component_iff (locus_eq _)).mp g) hlt hs

end LeanLibrary.RationalAttachments
