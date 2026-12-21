module

public import LeanLibrary.ComplexDynamics.AngularLog.Defs

public section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

theorem difference_data {g : ℂ → ℂ} {c a : ℂ} (h : ContinuousLanding c g) (ha : a ∈ filled c)
    {u : Angle} (hu : u ∈ accessDomain g a) :
    (∀ v, diffFamily g a (v,0) = 1) ∧ (∀ t, diffFamily g a (u,t) ≠ 0) := by
  -- BEGIN PROOF
  refine ⟨fun v => (difference_path (every_end h v) a).2, ?_⟩
  have hn : traceRay g (u : ℂ) ≠ a := hu
  exact filled_off_ray (every_end h u) ha (fun he => hn he.symm)
  -- END PROOF

end LeanLibrary.AngularLog
