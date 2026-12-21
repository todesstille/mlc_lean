module

public import LeanLibrary.ComplexDynamics.ClosedRay.Defs

public section

namespace LeanLibrary.ClosedRay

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

theorem radial_time_limit : Tendsto (fun s : unitInterval => - Real.log s.val) (𝓝[≠] (1 : unitInterval))
      (𝓝[>] (0 : ℝ)) := by
  -- BEGIN PROOF
  have hs : ContinuousAt (fun s : unitInterval => s.val) 1 :=
    continuousAt_subtype_val
  have hn : (1 : unitInterval).val ≠ 0 := by simp
  have hlog : ContinuousAt (fun s : unitInterval => - Real.log s.val) 1 :=
    ((Real.continuousAt_log hn).comp hs).neg
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : - Real.log (1 : unitInterval).val = 0 := by simp
    have ht : Tendsto (fun s : unitInterval => - Real.log s.val) (𝓝 (1 : unitInterval))
        (𝓝 (- Real.log (1 : unitInterval).val)) := hlog.tendsto
    rw [he] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · have hpos : ∀ᶠ s in 𝓝 (1 : unitInterval), 0 < s.val :=
      hs.tendsto (lt_mem_nhds (show 0 < (1 : unitInterval).val by simp))
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with s hp hne
    have hlt : s.val < 1 :=
      lt_of_le_of_ne s.property.2 fun he => hne (Subtype.ext he)
    exact neg_pos.mpr (Real.log_neg hp hlt)
  -- END PROOF

end LeanLibrary.ClosedRay
