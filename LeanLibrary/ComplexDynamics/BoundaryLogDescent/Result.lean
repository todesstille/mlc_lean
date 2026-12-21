module

public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Compact
public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Image
public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Data
public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Factor
public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Quotient
public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Exponential

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c a b : ℂ} {U : Set ℂ}

theorem distinct_logs (h : ContinuousLanding c g) (ht : uniformTails g)
    (ho : IsOpen U) (hw : Bornology.IsBounded U) (hi : frontier U ⊆ juliaBoundary c)
    (ha : a ∈ U) (hb : b ∉ closure U) (hfa : a ∈ filled c) (hfb : b ∈ filled c) :
    ∃ u ∈ boundaryAngles g U, ∃ v ∈ boundaryAngles g U,
      traceRay g u = traceRay g v ∧ angularRatio g a b u ≠ angularRatio g a b v := by
  by_contra! hno
  obtain ⟨hc,he⟩ := ratio_data h ht hfa hfb
    (show a ∉ frontier U by rw [ho.frontier_eq]; exact fun h => h.2 ha)
    (show b ∉ frontier U from fun h => hb (frontier_subset_closure h))
  let p := fun u : Angle => traceRay g u
  obtain ⟨L,hl⟩ := choose_factor (p := p) (f := angularRatio g a b) hno
  have hp : Continuous p := h.continuous.restrict
  have hm := factor_continuous (compact_angles h U) hp.continuousOn
    (show ContinuousOn (L ∘ p) (boundaryAngles g U) from hc.congr hl)
  have hn := descended_exp hl he
  have hj : p '' boundaryAngles g U = frontier U := boundary_image_angles h hi
  rw [hj] at hm hn
  exact boundary_log_obstruction ho hw ha hb hm hn

end LeanLibrary.BoundaryLogDescent
