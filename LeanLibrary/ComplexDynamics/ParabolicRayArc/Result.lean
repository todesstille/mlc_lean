module

public import LeanLibrary.ComplexDynamics.ParabolicRayArc.DoubleJump
public import LeanLibrary.ComplexDynamics.ParabolicRayArc.RelativeChord
public import LeanLibrary.ComplexDynamics.ParabolicRayArc.DoubleRay
public import LeanLibrary.ComplexDynamics.ParabolicRayArc.ArcClose
public import LeanLibrary.ComplexDynamics.ParabolicRayArc.EndpointSlope
public import LeanLibrary.ComplexDynamics.ParabolicRayArc.PositiveChord

public section
noncomputable section

namespace LeanLibrary.ParabolicRayArc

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
open LeanLibrary.FundamentalRayArc

variable {g : ℂ → ℂ} {c x u : ℂ} {p : ℕ}

theorem parabolic_arc (h : RayEnd c g u x) (hp : 0 < p) (hu : periodicDirection p u)
    (hd : deriv ((quadraticMap c)^[p]) x = 1) :
    shortArc (dynRay g u) x (2^p) ∧ Tendsto
      (fun t => angularQuotient (dynRay g u) x t (2^p*t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have ha := h.chart.toExternalSeries
  have hx : (quadraticMap c)^[p] x = x := endpoint_fixed ha hu.1 hu.2 h.landing
  have ht := punctured_limit ha hu.1 h.landing
  have hf := return_derivative c x p
  rw [hd] at hf
  refine ⟨arc_close ht (double_jump hf hx (probeCost (2^p))) ?_,
    endpoint_slope hf hx ht (fun _ hw => ray_step ha hu.1 hu.2 hw)⟩
  filter_upwards [arc_omission h.chart hu.1 (dyadic_scale hp), self_mem_nhdsWithin] with t hb hpos
  intro s hs
  have ht' : 0 < t := hpos
  apply relative_chord (landing_off_curve ha hu.1 h.landing t ht')
  rw [double_ray h.chart hu ht']
  exact hb s hs

end LeanLibrary.ParabolicRayArc
