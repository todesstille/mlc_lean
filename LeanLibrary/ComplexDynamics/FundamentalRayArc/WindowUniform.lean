module

public import LeanLibrary.ComplexDynamics.FundamentalRayArc.Defs

public section

namespace LeanLibrary.FundamentalRayArc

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
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait
open LeanLibrary.CyclicOrder
open LeanLibrary.MonotoneExpansion
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison

theorem window_uniform {g : ℂ → ℂ} {c u : ℂ} {D t : ℝ}
    (h : ExteriorChart c g) (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    {w : ℂ} (hw : w ∈ unitBall) (hw' : omitFactor w ≤ probeCost D) :
    ‖rayWindow g u D t w - dynRay g u t‖ ≤
      probeCost D * ‖dynRay g u (D^2*t) - dynRay g u t‖ := by
  -- BEGIN PROOF
  have hr := fun z (hz : z ∈ unitBall) => probe_depth hu hd ht hz
  have hi := arg_inj hu hd ht (fun _ hz => probe_strip hd ht hs hz)
  obtain ⟨ha, hj⟩ := window_regular h (fun _ hz => (hr _ hz).1) (arg_analytic u hd t) hi
  have he := disk_omission ha hj hw (window_omits h hu hd ht (le_refl 2) hr)
  rw [(window_values g u hd t).1] at he
  exact he.trans (mul_le_mul_of_nonneg_right hw' (norm_nonneg _))
  -- END PROOF

end LeanLibrary.FundamentalRayArc
