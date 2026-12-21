module

public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Select
public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Forward
public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Limits
public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Pair
public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Membership
public import LeanLibrary.ComplexDynamics.ItineraryCriterion.Ray

public section
noncomputable section

namespace LeanLibrary.ItineraryCriterion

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
open LeanLibrary.FreePeriodicReturn
open LeanLibrary.FreeRepulsion
open LeanLibrary.FixedRayCycle
open LeanLibrary.FreePortrait
open LeanLibrary.HighRayError
open LeanLibrary.FarAsymptotic
open LeanLibrary.SlitEstimate
open LeanLibrary.FarTipLimit
open LeanLibrary.AngleItinerary

variable {A : Set ℂ} {c u v w : ℂ} {p : ℕ}

theorem itinerary_iff (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (hp : 0 < p) (hu : u ∈ A) (hv : v ∈ A) (heu : squareIter p u = u)
    (hev : squareIter p v = v) (hw : ‖w‖ = 1) (hn : w ∉ A)
    (hm : MapsTo (parameterRay w) (Ioi 0) (freePart A c)) :
    freeTip c u = freeTip c v ↔ sameItinerary w u v := by
  constructor
  · intro he
    apply itinerary_necessary h hu hv hw hn
    filter_upwards [ray_point hm] with H hH
    have hd := connectedComponentIn_subset _ _ hH
    exact equal_symbols h hd hu hv ((free_pair_iff h hc hH hp hu hv heu hev).mp he)
  · intro hs
    obtain ⟨H,hH,ha⟩ := ((ray_point hm).and (eventually_expand h hu hv hw hn hs p)).exists
    exact (free_pair_iff h hc hH hp hu hv heu hev).mpr
      (coincidence_of_expansion h (connectedComponentIn_subset _ _ hH) hu hv hp heu hev ha)

theorem exterior_pair_iff (hp : 0 < p) (hu : periodicDirection p u) (hv : periodicDirection p v)
    (hw : ‖w‖ = 1) (hn : w ∉ pairOrbit p u v) {H : ℝ} (hh : 0 < H) :
    freeTip (parameterRay w H) u = freeTip (parameterRay w H) v ↔ sameItinerary w u v := by
  have h := pair_cuts hp hu hv
  obtain ⟨ha,hb⟩ := pair_members u v hp
  exact itinerary_iff h (ray_free h hw hn hh) hp ha hb hu.2 hv.2 hw hn (part_of_ray h hw hn hh)

theorem interior_pair_iff (hp : 0 < p) (hu : periodicDirection p u) (hv : periodicDirection p v)
    (hc : c ∈ mandelbrotSet) (hr : c ∉ rayTips (pairOrbit p u v))
    (hw : ‖w‖ = 1) (hn : w ∉ pairOrbit p u v)
    (hm : MapsTo (parameterRay w) (Ioi 0) (freePart (pairOrbit p u v) c)) :
    together c u v ↔ sameItinerary w u v := by
  have h := pair_cuts hp hu hv
  have hf := (free_inside h hc).mpr hr
  obtain ⟨ha,hb⟩ := pair_members u v hp
  exact (inside_coincidence h hf hc ha hb).trans
    (itinerary_iff h hf hp ha hb hu.2 hv.2 hw hn hm)

end LeanLibrary.ItineraryCriterion
