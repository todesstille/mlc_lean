module

public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Defs

public section

namespace LeanLibrary.UpperRayBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua
open LeanLibrary.MandelbrotConnected
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.BottcherUniqueness LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions LeanLibrary.ParabolicRoots LeanLibrary.PeriodicLanding
open LeanLibrary.ParameterRays
open LeanLibrary.UpperRayContinuity

theorem truncated_crossing {γ : ℝ → ℂ} {x : ℂ} {a t s r : ℝ} (hc : ContinuousOn γ (Ici a))
    (ht : a ≤ t) (hs : t ≤ s) (ho : γ t ∉ ball x r) (hi : γ s ∈ ball x r) :
    ∃ b ∈ Icc t s, γ b ∈ sphere x r := by
  -- BEGIN PROOF
  have hd : ContinuousOn (fun b => dist (γ b) x) (Icc t s) :=
    (continuous_id.dist (continuous_const : Continuous (fun _ : ℂ => x))).comp_continuousOn
      (hc.mono fun _ hb => ht.trans hb.1)
  have hr : r ∈ Icc (dist (γ s) x) (dist (γ t) x) :=
    ⟨(mem_ball.mp hi).le, le_of_not_gt fun h => ho (mem_ball.mpr h)⟩
  obtain ⟨b, hb, he⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs) hd hr
  exact ⟨b, hb, mem_sphere.mpr he⟩
  -- END PROOF

end LeanLibrary.UpperRayBarrier
