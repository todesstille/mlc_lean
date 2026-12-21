module

public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Finite
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Inside
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Phase
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Recover
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Continuous
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Miss
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Combine
public import LeanLibrary.ComplexDynamics.FiniteRayCuts.Necessary

public section
noncomputable section

namespace LeanLibrary.FiniteRayCuts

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

variable {A : Set ℂ} {c u : ℂ}

theorem free_inside (h : FiniteCuts A) (hc : c ∈ mandelbrotSet) :
    c ∈ freeParameters A ↔ c ∉ rayTips A := by
  constructor
  · rintro hf ⟨v,hv,hl⟩
    exact avoids_landing hf hv hl
  · intro hn
    apply simultaneous_avoidance h.finite
    intro v hv
    obtain ⟨x,hx⟩ := h.lands v hv
    exact tip_avoided hc (h.system.1 v hv) hx (fun he => hn ⟨v,hv,he.symm ▸ hx⟩)

theorem free_outside (h : FiniteCuts A) (hc : c ∈ escapingParameters) :
    c ∈ freeParameters A ↔ paramPhase c ∉ A := by
  constructor
  · intro hf ha
    obtain ⟨_,hp,he⟩ := phase_inverse hc
    exact (interior_subset hf) _ ha _ hp he
  · intro hn
    apply simultaneous_avoidance h.finite
    intro v hv
    have he : paramPhase c ≠ v := fun eq => hn (eq.symm ▸ hv)
    filter_upwards [(phase_continuous hc).eventually (eventually_ne_nhds he)] with d hd
    intro t ht ht'
    exact hd (ht' ▸ phase_value (h.system.1 v hv) ht)

end LeanLibrary.FiniteRayCuts
