module

public import LeanLibrary.ComplexDynamics.SemicircleLift.Negative
public import LeanLibrary.ComplexDynamics.SemicircleLift.Landing
public import LeanLibrary.ComplexDynamics.SemicircleLift.Even
public import LeanLibrary.ComplexDynamics.SemicircleLift.Symmetry
public import LeanLibrary.ComplexDynamics.SemicircleLift.Turn
public import LeanLibrary.ComplexDynamics.SemicircleLift.Distinct
public import LeanLibrary.ComplexDynamics.SemicircleLift.Difference
public import LeanLibrary.ComplexDynamics.SemicircleLift.Exp

public section
noncomputable section

namespace LeanLibrary.SemicircleLift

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
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity

variable {g : ℂ → ℂ} {c x u v : ℂ}

theorem negative_end (h : RayEnd c g u x) : RayEnd c g (-u) (-x) :=
  negative_lands h (fun _ ht => negative_ray h ht)

theorem lift_exp (h : RayEnd c g u x) (hx : x ≠ 0) :
    Complex.exp (logTip g x u) = (2*x)*u :=
  lift_exponential h (opposite_tip hx) (negative_end h)

theorem lifted_semicircle (h : RayEnd c g u x) (k : RayEnd c g v x) (hx : x ≠ 0) :
    |angularLift g x u - angularLift g x v| < Real.pi := by
  have hn := opposite_tip hx
  have hk := negative_end k
  exact lift_bound h.unit hk.unit (different_directions h hk hn)
    (reciprocity h hk hn) (antipodal_turn (antipodal_difference (even_closed_numerator k)))

end LeanLibrary.SemicircleLift
