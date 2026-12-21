module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Defs

public section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

theorem log_detects_turn {g : ℂ → ℂ} {c a b : ℂ} {u v : Angle} (h : ContinuousLanding c g)
    (ha : a ∈ filled c) (hb : b ∈ filled c) (he : traceRay g u = traceRay g v)
    (h1 : traceRay g u ≠ a) (h2 : traceRay g u ≠ b)
    (hn : angularRatio g a b u ≠ angularRatio g a b v) :
    separation g u v (traceRay g u) a ≠ separation g u v (traceRay g u) b := by
  -- BEGIN PROOF
  have hexp (w : Angle) (hwa : traceRay g (w : ℂ) ≠ a) (hwb : traceRay g (w : ℂ) ≠ b) :
      Complex.exp (angularRatio g a b w) = pointRatio a b (traceRay g w) := by
    have hw : (w : ℂ) ≠ 0 := norm_ne_zero_iff.mp
      (by rw [(circle_properties.2 (w : ℂ)).mp w.property]; exact one_ne_zero)
    rw [angularRatio, Complex.exp_sub, angular_exp h ha hwa, angular_exp h hb hwb, pointRatio]
    exact mul_div_mul_left _ _ hw
  have he' : Complex.exp (angularRatio g a b u) = Complex.exp (angularRatio g a b v) := by
    rw [hexp u h1 h2, hexp v (he ▸ h1) (he ▸ h2), he]
  intro hs
  apply hn
  apply Complex.ext
  · apply Real.exp_injective
    simpa only [Complex.norm_exp] using congrArg (fun z : ℂ => ‖z‖) he'
  · simp only [separation, turn] at hs
    simp only [angularRatio, Complex.sub_im, angularLog, ← he]
    linarith
  -- END PROOF

end LeanLibrary.RoomSeparation
