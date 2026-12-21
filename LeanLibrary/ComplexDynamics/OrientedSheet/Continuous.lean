module

public import LeanLibrary.ComplexDynamics.OrientedSheet.Defs

public section

namespace LeanLibrary.OrientedSheet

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

theorem oriented_continuous {U : Set ℂ} {u : ℂ} {a b : ℝ} {F G : ℂ × ℝ → ℂ}
    (hu : ‖u‖ = 1) (hg : RawRoot U a F G) (hb : a/2 < b)
    (hh : ∀ c ∈ U, potential c 0 < b) : ContinuousOn (fixRoot G u b) (stripOver U a) := by
  -- BEGIN PROOF
  have hi : Continuous (fun p : ℂ × ℝ => (p.1, b)) :=
    continuous_fst.prodMk continuous_const
  have hm : MapsTo (fun p : ℂ × ℝ => (p.1, b)) (stripOver U a) (stripOver U a) :=
    fun p hp => ⟨hp.1, hb⟩
  have hn : ContinuousOn (fun p : ℂ × ℝ => upperRay p.1 u b) (stripOver U a) := by
    intro p hp
    exact ((joint_upper hu (p.1, b) (hh p.1 hp.1)).comp_of_eq
      (hi.continuousAt (x := p)) rfl).continuousWithinAt
  have hd : ContinuousOn (fun p : ℂ × ℝ => G (p.1, b)) (stripOver U a) :=
    hg.continuous.comp hi.continuousOn hm
  exact (hn.div hd (fun p hp => hg.nonzero _ (hm hp))).mul hg.continuous
  -- END PROOF

end LeanLibrary.OrientedSheet
