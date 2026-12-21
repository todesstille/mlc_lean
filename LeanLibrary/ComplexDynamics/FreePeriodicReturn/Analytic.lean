module

public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Defs

public section

namespace LeanLibrary.FreePeriodicReturn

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
open LeanLibrary.ParabolicRayLimit
open LeanLibrary.RationalLanding LeanLibrary.PeriodicDirections
open LeanLibrary.PeriodicParameterLanding
open LeanLibrary.RightRoot
open LeanLibrary.DeepApproximation
open LeanLibrary.HighRayAnalyticity
open LeanLibrary.HighRayLevels
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent
open LeanLibrary.RayAgreement
open LeanLibrary.CompleteRays
open LeanLibrary.FarParameter
open LeanLibrary.FarSeparation
open LeanLibrary.FarLanding
open LeanLibrary.FiniteRayCuts
open LeanLibrary.FreeComponents
open LeanLibrary.RayNormalFamily
open LeanLibrary.FreeLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.MultiplierComparison LeanLibrary.AnalyticLanding

theorem branch_multiplier {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (p : ℕ) :
    AnalyticAt ℂ (fun d => deriv ((quadraticMap d)^[p]) (f d)) c := by
  -- BEGIN PROOF
  have h (n : ℕ) :
      AnalyticAt ℂ (fun d => (quadraticMap d)^[n] (f d)) c ∧
        AnalyticAt ℂ (fun d => deriv ((quadraticMap d)^[n]) (f d)) c := by
    induction n with
    | zero =>
        simpa only [Function.iterate_zero, id_eq, deriv_id] using
          And.intro hf (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) c)
    | succ n ih =>
        constructor
        · simp only [Function.iterate_succ_apply', quadraticMap_def]
          exact (ih.1.fun_pow 2).fun_add analyticAt_id
        · have he (d : ℂ) : deriv ((quadraticMap d)^[n.succ]) (f d) =
              (2 * (quadraticMap d)^[n] (f d)) * deriv ((quadraticMap d)^[n]) (f d) := by
            rw [Function.iterate_succ', deriv_comp, deriv_quadraticMap]
            · exact differentiableAt_quadraticMap _ _
            · exact iterate_differentiable n d (f d)
          simp only [he]
          exact (analyticAt_const.fun_mul ih.1).fun_mul ih.2
  exact (h p).2
  -- END PROOF

end LeanLibrary.FreePeriodicReturn
