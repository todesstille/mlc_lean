module

public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Defs

public section

namespace LeanLibrary.ParabolicRayLimit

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
open LeanLibrary.UpperRayBarrier

theorem cluster_avoids_trap {u c x : ℂ} {s r : ℝ} (hc : c ∈ endPoints (parameterRay u)) (hs : 0 < s)
    (hr : r < dist c x) (hh : ∀ᶠ d in 𝓝 c, ∀ t : ℝ, 0 < t → t ≤ s →
      parameterRay u t = d → d ∈ ball x r) : False := by
  -- BEGIN PROOF
  obtain ⟨t, hpos, ht, hlim⟩ := sample_endpoint hc
  have hs' : ∀ᶠ n in atTop, t n < s := ht.eventually (gt_mem_nhds hs)
  have ho : IsOpen {d : ℂ | r < dist d x} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hd : ∀ᶠ d : ℂ in 𝓝 c, r < dist d x := ho.mem_nhds hr
  have hf : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hs', hlim.eventually hh, hlim.eventually hd] with n hn htrap hout
    exact hout.not_gt (mem_ball.mp (htrap (t n) (hpos n) hn.le rfl))
  exact hf.exists.choose_spec
  -- END PROOF

end LeanLibrary.ParabolicRayLimit
