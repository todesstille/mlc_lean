module

public import LeanLibrary.ComplexDynamics.SheetDescent.Orbit
public import LeanLibrary.ComplexDynamics.SheetDescent.Height
public import LeanLibrary.ComplexDynamics.SheetDescent.Continuous
public import LeanLibrary.ComplexDynamics.SheetDescent.Square
public import LeanLibrary.ComplexDynamics.SheetDescent.Analytic
public import LeanLibrary.ComplexDynamics.SheetDescent.Overlap

public section
noncomputable section

namespace LeanLibrary.SheetDescent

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

theorem single_descent {U A : Set ℂ} {T a : ℝ} {u : ℂ} {F : ℂ × ℝ → ℂ}
    (h : Patch U A T) (hu : u ∈ A) (hf : Sheet U (u^2) a F) (ha : 0 ≤ a) :
    ∃ G, Sheet U u (a/2) G ∧ ∀ c ∈ U, ∀ t : ℝ, a/2 < t →
      quadraticMap c (G (c,t)) = F (c,2*t) := by
  obtain ⟨G,hg,hm⟩ := oriented_exists h hu hf ha
  refine ⟨G,⟨hg.continuous,?_,?_,fun c hc t ht => hg.nonzero (c,t) ⟨hc,ht⟩,hm⟩,
    fun _ hc _ ht => root_step hg hc ht⟩
  · intro t ht c hc
    exact lift_analytic (g := fun d => G (d,t)) (root_slice hg h.domain hc ht)
      (hg.nonzero (c,t) ⟨hc,ht⟩) (shifted_analytic hf hg h.domain hc ht)
  · intro c hc t ht
    exact root_height hf hc ht (root_step hg hc ht)

end LeanLibrary.SheetDescent
