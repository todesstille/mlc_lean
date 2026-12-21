module

public import LeanLibrary.ComplexDynamics.FreeComponents.Open
public import LeanLibrary.ComplexDynamics.FreeComponents.Closure
public import LeanLibrary.ComplexDynamics.FreeComponents.Section
public import LeanLibrary.ComplexDynamics.FreeComponents.Connected
public import LeanLibrary.ComplexDynamics.FreeComponents.Impossible
public import LeanLibrary.ComplexDynamics.FreeComponents.Direction
public import LeanLibrary.ComplexDynamics.FreeComponents.Entire
public import LeanLibrary.ComplexDynamics.FreeComponents.Far

public section
noncomputable section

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

variable {A : Set ℂ} {c : ℂ}

theorem part_escapes (h : FiniteCuts A) (hc : c ∈ freeParameters A) :
    ∃ d ∈ freePart A c, d ∈ escapingParameters := by
  by_contra hn
  have hi : freePart A c ⊆ mandelbrotSet :=
    fun d hd => Classical.byContradiction fun hm => hn ⟨d,hd,hm⟩
  exact contained_impossible h hc (free_part_open hc) hi (tips_connected h)
    (part_cover h hi (free_boundary hc))

theorem part_ray (h : FiniteCuts A) (hc : c ∈ freeParameters A) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ∉ A ∧ MapsTo (parameterRay u) (Ioi 0) (freePart A c) := by
  obtain ⟨d,hd,he⟩ := part_escapes h hc
  have hn := (free_outside h he).mp (connectedComponentIn_subset _ _ hd)
  obtain ⟨hu,hs,hv⟩ := phase_inverse he
  exact ⟨_,hu,hn,entire_ray hd hu hs hv (ray_free h hu hn)⟩

theorem part_far (h : FiniteCuts A) (hc : c ∈ freeParameters A) :
    (freePart A c ∩ farSet).Nonempty := by
  obtain ⟨u,hu,_,hm⟩ := part_ray h hc
  obtain ⟨t,ht,hd⟩ := ((eventually_gt_atTop (0:ℝ)).and (ray_far hu)).exists
  exact ⟨_,hm ht,hd⟩

end LeanLibrary.FreeComponents
