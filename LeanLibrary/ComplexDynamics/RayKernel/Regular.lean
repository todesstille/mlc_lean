module

public import LeanLibrary.ComplexDynamics.RayKernel.Defs

public section

namespace LeanLibrary.RayKernel

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay

theorem kernel_off_corner {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y)
    (p : unitInterval × unitInterval) (hne : radiusArg v p.2 ≠ radiusArg u p.1) :
    ContinuousAt (rayKernel g u v x y) p := by
  -- BEGIN PROOF
  have ha := ((numerator_path h).comp continuous_fst).continuousAt (x := p)
  have hb := ((numerator_path k).comp continuous_snd).continuousAt (x := p)
  have hz := ((radius_ends u).2.2.comp continuous_fst).continuousAt (x := p)
  have hw := ((radius_ends v).2.2.comp continuous_snd).continuousAt (x := p)
  unfold rayKernel diffKernel
  exact ha.sub (hz.mul ((hb.sub ha).div (hw.sub hz) (sub_ne_zero.mpr hne)))
  -- END PROOF

end LeanLibrary.RayKernel
