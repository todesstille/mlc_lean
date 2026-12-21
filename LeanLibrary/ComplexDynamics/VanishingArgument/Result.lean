module

public import LeanLibrary.ComplexDynamics.VanishingArgument.Uniqueness
public import LeanLibrary.ComplexDynamics.VanishingArgument.AlongContinuous
public import LeanLibrary.ComplexDynamics.VanishingArgument.AlongExp
public import LeanLibrary.ComplexDynamics.VanishingArgument.QuotientExp
public import LeanLibrary.ComplexDynamics.VanishingArgument.Principal
public import LeanLibrary.ComplexDynamics.VanishingArgument.ArcEndpoint
public import LeanLibrary.ComplexDynamics.VanishingArgument.SubtractLinear

public section
noncomputable section

namespace LeanLibrary.VanishingArgument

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
open LeanLibrary.ParabolicRayArc

variable {γ L : ℝ → ℂ} {u x : ℂ} {D : ℝ}

theorem arc_log_limit (hd : 1 ≤ D) (hu : u ≠ 0) (hc : ContinuousOn L (Ioi 0))
    (he : ∀ t : ℝ, 0 < t → Complex.exp (L t) = (γ t-x)*u)
    (ha : shortArc γ x D)
    (hl : Tendsto (fun t => angularQuotient γ x t (D*t)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun t => L (D*t) - L t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun t => Complex.log (angularQuotient γ x t (D*t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.log_one] using hl.clog Complex.one_mem_slitPlane
  apply hh.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc t (D*t),
      ‖angularQuotient γ x t s - 1‖ < 1 from ha, self_mem_nhdsWithin] with t hb ht
  have ht' : 0 < t := ht
  have hdt : t ≤ D*t := le_mul_of_one_le_left ht'.le hd
  have hs : Icc t (D*t) ⊆ Ioi 0 := fun _ h => ht'.trans_le h.1
  let M := fun s => L s - L t
  have hm : ContinuousOn M (Icc t (D*t)) := (hc.mono hs).sub continuousOn_const
  have hp : ∀ s ∈ Icc t (D*t), 0 < (Complex.exp (M s)).re := by
    intro s h
    dsimp [M]
    rw [quotient_exp hu he (hs h) ht']
    exact positive_chord (hb s h)
  obtain ⟨hf,hi⟩ := principal_continuous hm hp
  have hv := arc_endpoint (M := M) hd ht' (sub_self _)
    (fun _ h => arc_log_unique isPreconnected_Icc (left_mem_Icc.mpr hdt) h hm) hf hi
  dsimp [M] at hv
  rw [quotient_exp hu he (ht'.trans_le hdt) ht'] at hv
  exact hv.symm

end LeanLibrary.VanishingArgument
