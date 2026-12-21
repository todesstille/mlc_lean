module

public import LeanLibrary.ComplexDynamics.OrientedSheet.Time
public import LeanLibrary.ComplexDynamics.OrientedSheet.Equation
public import LeanLibrary.ComplexDynamics.OrientedSheet.Normalize
public import LeanLibrary.ComplexDynamics.OrientedSheet.Continuous
public import LeanLibrary.ComplexDynamics.OrientedSheet.Valid
public import LeanLibrary.ComplexDynamics.OrientedSheet.Anchor
public import LeanLibrary.ComplexDynamics.OrientedSheet.Interval

public section
noncomputable section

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

theorem oriented_exists {U A : Set ℂ} {T a : ℝ} {u : ℂ} {F : ℂ × ℝ → ℂ}
    (h : Patch U A T) (hu : u ∈ A) (hf : Sheet U (u^2) a F) (ha : 0 ≤ a) :
    ∃ G, RawRoot U a F G ∧
      ∀ c ∈ U, ∀ t : ℝ, a/2 < t → potential c 0 < t → G (c,t) = upperRay c u t := by
  obtain ⟨G,hg⟩ := raw_exists h (h.system.2 hu) hf ha
  obtain ⟨b,hb,hh⟩ := sheet_anchor (a := a) h
  have hn := h.system.1 u hu
  have hr := anchor_ratio (u := u) hg hb
    (fun c hc => high_square hn hf ha hc hb (hh c hc))
  have hk := oriented_equation hg (oriented_continuous hn hg hb hh) hr
  refine ⟨_,hk,?_⟩
  intro c hc
  exact oriented_high hn hk hc (fun _ ht => high_square hn hf ha hc ht)
    hb (hh c hc) (oriented_anchor hg hb c hc)

end LeanLibrary.OrientedSheet
