module

public import LeanLibrary.ComplexDynamics.FreePortrait.Select
public import LeanLibrary.ComplexDynamics.FreePortrait.Periodic
public import LeanLibrary.ComplexDynamics.FreePortrait.Symmetry
public import LeanLibrary.ComplexDynamics.FreePortrait.Inside
public import LeanLibrary.ComplexDynamics.FreePortrait.Orbit
public import LeanLibrary.ComplexDynamics.FreePortrait.Union
public import LeanLibrary.ComplexDynamics.FreePortrait.Cut

public section
noncomputable section

namespace LeanLibrary.FreePortrait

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

variable {A : Set ℂ} {c d u v : ℂ} {p : ℕ}

theorem free_pair_near (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (hp : 0 < p) (hu : u ∈ A) (hv : v ∈ A) (heu : squareIter p u = u)
    (hev : squareIter p v = v) (he : freeTip c u = freeTip c v) :
    (fun z => freeTip z u) =ᶠ[𝓝 c] (fun z => freeTip z v) := by
  obtain ⟨f,hf⟩ := fixed_mark (free_periodic h hu hc heu)
    (repelling_ne_one (free_repelling h hu hc hp heu))
  have hl := point_agrees_mark (g := fun z => freeTip z u) hf
    (free_analytic h hu c hc).continuousAt rfl (period_near h hu hc heu)
  have hr := point_agrees_mark (g := fun z => freeTip z v) hf
    (free_analytic h hv c hc).continuousAt he.symm (period_near h hv hc hev)
  exact hl.symm.trans hr

theorem free_pair_iff (h : FiniteCuts A) (hc : c ∈ freeParameters A) (hd : d ∈ freePart A c)
    (hp : 0 < p) (hu : u ∈ A) (hv : v ∈ A)
    (heu : squareIter p u = u) (hev : squareIter p v = v) :
    freeTip c u = freeTip c v ↔ freeTip d u = freeTip d v := by
  have hm := connectedComponentIn_subset _ _ hd
  exact ⟨fun he => far_extend (free_analytic h hu) (free_analytic h hv) hm
    (part_symmetric hc hd) (free_pair_near h hc hp hu hv heu hev he),
    fun he => far_extend (free_analytic h hu) (free_analytic h hv) hc hd
      (free_pair_near h hm hp hu hv heu hev he)⟩

end LeanLibrary.FreePortrait
