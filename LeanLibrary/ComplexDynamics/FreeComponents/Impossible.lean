module

public import LeanLibrary.ComplexDynamics.FreeComponents.Defs

public section

namespace LeanLibrary.FreeComponents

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

theorem contained_impossible {A : Set ℂ} {c : ℂ} (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (ho : IsOpen (freePart A c)) (hi : freePart A c ⊆ mandelbrotSet)
    (hk : IsPreconnected (rayTips A)ᶜ)
    (he : (rayTips A)ᶜ ⊆ freePart A c ∪ (closure (freePart A c))ᶜ) : False := by
  -- BEGIN PROOF
  have hd : (rayTips A)ᶜ ∩ (freePart A c ∩ (closure (freePart A c))ᶜ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    exact hz.2.2 (subset_closure hz.2.1)
  have hc' : c ∈ freePart A c := mem_connectedComponentIn hc
  rcases isPreconnected_iff_subset_of_disjoint.mp hk _ _ ho
      isClosed_closure.isOpen_compl he hd with hl | hr
  · have h3 : (3 : ℂ) ∈ (rayTips A)ᶜ := fun ht =>
      notMem_mandelbrotSet_three (tips_in_set h ht)
    exact notMem_mandelbrotSet_three (hi (hl h3))
  · have ht : c ∈ (rayTips A)ᶜ := (free_inside h (hi hc')).mp hc
    exact hr ht (subset_closure hc')
  -- END PROOF

end LeanLibrary.FreeComponents
