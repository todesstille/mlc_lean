module

public import LeanLibrary.ComplexDynamics.UnremovableSlit.Probes
public import LeanLibrary.ComplexDynamics.UnremovableSlit.Along
public import LeanLibrary.ComplexDynamics.UnremovableSlit.Period
public import LeanLibrary.ComplexDynamics.UnremovableSlit.Glue
public import LeanLibrary.ComplexDynamics.UnremovableSlit.Both
public import LeanLibrary.ComplexDynamics.UnremovableSlit.Contradiction

public section
noncomputable section

namespace LeanLibrary.UnremovableSlit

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
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum LeanLibrary.PrimaryWake LeanLibrary.RepellingOrbitTips
open LeanLibrary.MovingDiskLog
open LeanLibrary.MovingRayTurn
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.OrbitTurnSum
open LeanLibrary.BlockRotation
open LeanLibrary.TurnSign
open LeanLibrary.ParabolicRayPeriod
open LeanLibrary.ParabolicCriticalOrbit LeanLibrary.ParabolicLanding LeanLibrary.JuliaExpansion
open LeanLibrary.BoundaryParametrization LeanLibrary.SeparatedLanding LeanLibrary.PeriodicFiber LeanLibrary.FixedPointAccess
open LeanLibrary.PeriodicPointAccess
open LeanLibrary.ItineraryCriterion LeanLibrary.FiniteRayCuts LeanLibrary.FreeLanding
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeRepulsion LeanLibrary.ParabolicRayLimit
open LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.PrimitiveParameter
open LeanLibrary.CenterPolynomial
open LeanLibrary.CenterRootBijection
open LeanLibrary.WindowLogarithm
open LeanLibrary.LogSeparation
open LeanLibrary.ClosedParameters LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.PairComplement
open LeanLibrary.LocalSlit
open LeanLibrary.SlitRatio
open LeanLibrary.SlitConnectivity
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.PeriodicSeparation
open LeanLibrary.RegularPathGap
open LeanLibrary.FarParameter LeanLibrary.FarAsymptotic LeanLibrary.FarTipLimit LeanLibrary.FreePeriodicReturn LeanLibrary.FreeComponents
open LeanLibrary.TransverseAngles
open LeanLibrary.LateralSigns
open LeanLibrary.LateralJump

theorem tip_does_not_extend {p : ℕ} {A : Set ℂ} {v r : ℂ} (h : FiniteCuts A)
    (hv : v ∈ A) (hn : 0 < p) (hp : periodicDirection p v) (hr : ParameterLands (v^2) r) :
    ¬ TipExtension A v r := by
  rintro ⟨B,U,ho,hrU,hc,he⟩
  obtain ⟨δ,hd⟩ := slit_width h hv
  have hr' : Tendsto (parameterRay (v^2)) (𝓝[>] (0:ℝ)) (𝓝 r) := hr
  obtain ⟨a,ha,hu⟩ := (eventually_mem_nhdsWithin.and (hr'.eventually (ho.mem_nhds hrU))).exists
  have ha' : 0 < a := ha
  obtain ⟨b,hb,hg⟩ := ((eventually_gt_atTop a).and (far_jump h hv hd)).exists
  obtain ⟨hm,ht⟩ := probe_data hd.positive
  have hl := glued_distance (v := v) (H := a) (B := B)
    (fun _ hw hw' => continuous_gluing h hv hd ha' hw hw' ho hu hc he) hm ht
  have hr' := regular_segment (b := b) hn
    (show ‖v^2‖ = 1 by rw [norm_pow,hp.1,one_pow]) ha'
  have path : ∀ w : ℕ → ℝ, (∀ i, |w i| ≤ δ ∧ w i ≠ 0) → Tendsto w atTop (𝓝 0) →
      PeriodPath p (parameterRay (v^2)) (Icc a b) (fun i => lateralPoint v (w i))
        (fun i => lateralTip v (w i)) :=
    fun _ hw hw' => path_data h hv hp hd ha' hw (follow_ray hp.1 ha' hw')
  have hp' := path (probes δ) (fun i => ⟨by rw [abs_of_pos (hm i).1]; exact (hm i).2,
    (hm i).1.ne'⟩) ht
  have hq := path (fun i => -probes δ i) (fun i => ⟨by
    rw [abs_neg,abs_of_pos (hm i).1]; exact (hm i).2,neg_ne_zero.mpr (hm i).1.ne'⟩)
    (by simpa using ht.neg)
  exact no_gap_limit hm hg (transfer_along hn isCompact_Icc isPreconnected_Icc hr' hp' hq
    (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hl)

end LeanLibrary.UnremovableSlit
