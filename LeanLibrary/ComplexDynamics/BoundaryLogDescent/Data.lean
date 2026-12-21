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

theorem ratio_data {g : ℂ → ℂ} {c a b : ℂ} {U : Set ℂ}
    (h : ContinuousLanding c g) (ht : uniformTails g) (ha : a ∈ filled c) (hb : b ∈ filled c)
    (hna : a ∉ frontier U) (hnb : b ∉ frontier U) :
    ContinuousOn (angularRatio g a b) (boundaryAngles g U) ∧
    ∀ u ∈ boundaryAngles g U, Complex.exp (angularRatio g a b u) =
      pointRatio a b (traceRay g u) := by
  -- BEGIN PROOF
  have hav (u : Angle) (hu : u ∈ boundaryAngles g U) : u ∈ accessDomain g a :=
    fun he => hna (he ▸ hu)
  have hbv (u : Angle) (hu : u ∈ boundaryAngles g U) : u ∈ accessDomain g b :=
    fun he => hnb (he ▸ hu)
  constructor
  · intro u hu
    exact ((angular_log_continuous h ht ha (hav u hu)).sub
      (angular_log_continuous h ht hb (hbv u hu))).continuousWithinAt
  · intro u hu
    have hn : (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp
      (by rw [(circle_properties.2 (u : ℂ)).mp u.property]; exact one_ne_zero)
    rw [angularRatio, Complex.exp_sub, angular_exp h ha (hav u hu),
      angular_exp h hb (hbv u hu), pointRatio]
    exact mul_div_mul_left _ _ hn
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
