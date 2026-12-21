module

public import LeanLibrary.ComplexDynamics.FundamentalRayArc.Radius
public import LeanLibrary.ComplexDynamics.FundamentalRayArc.OmitMono
public import LeanLibrary.ComplexDynamics.FundamentalRayArc.AlongMap
public import LeanLibrary.ComplexDynamics.FundamentalRayArc.AlongValue
public import LeanLibrary.ComplexDynamics.FundamentalRayArc.WindowUniform
public import LeanLibrary.ComplexDynamics.FundamentalRayArc.ScaleArc

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c u : ℂ} {D : ℝ}

theorem arc_omission (h : ExteriorChart c g) (hu : ‖u‖ = 1) (hd : 2 ≤ D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc t (D*t),
      ‖dynRay g u s - dynRay g u t‖ ≤
        probeCost D * ‖dynRay g u (D^2*t) - dynRay g u t‖ := by
  filter_upwards [small_depth hd] with t ht
  intro s hs
  obtain ⟨v,hv,rfl⟩ := scale_arc ht.1 hs
  obtain ⟨hw,hw'⟩ := omit_mono (along_radius hd hv) (probe_inside hd)
  rw [← along_value g u t (along_map hd hv)]
  exact window_uniform h hu hd ht.1 ht.2 hw hw'

end LeanLibrary.FundamentalRayArc
