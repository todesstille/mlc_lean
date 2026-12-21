module

public import LeanLibrary.ComplexDynamics.FarLanding.Zero
public import LeanLibrary.ComplexDynamics.FarLanding.Double
public import LeanLibrary.ComplexDynamics.FarLanding.Iterate
public import LeanLibrary.ComplexDynamics.FarLanding.Compact
public import LeanLibrary.ComplexDynamics.FarLanding.Cluster
public import LeanLibrary.ComplexDynamics.FarLanding.Collapse

public section
noncomputable section

namespace LeanLibrary.FarLanding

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

variable {A : Set ℂ} {c u : ℂ}

theorem low_diameter (hs : angularSystem A) (hc : c ∈ freeParameters A)
    (hd : c ∈ farSet) (n : ℕ) :
    ∀ u ∈ A, ∀ s ∈ lowRange c n, ∀ t ∈ lowRange c n,
      ‖fullRay c u s - fullRay c u t‖ ≤ thinLevel n * (4 / basinRadius c) := by
  induction n with
  | zero => exact fun _ hu _ ha _ hb => low_start hs hc hu ha hb
  | succ n ih =>
    intro v hv s ha t hb
    obtain ⟨hl,ha'⟩ := range_double hd ha
    obtain ⟨hr,hb'⟩ := range_double hd hb
    exact low_step hs hc hv hd hl hr (ih _ (hs.2 hv) _ ha' _ hb')

theorem far_lands (hs : angularSystem A) (hc : c ∈ freeParameters A)
    (hu : u ∈ A) (hd : c ∈ farSet) : ∃ x, FullLands c u x := by
  have he : (endPoints (fullRay c u)).Subsingleton := by
    intro x hx y hy
    apply all_diameters (C := 4 / basinRadius c)
    intro n
    exact cluster_diameter ((cutoff_data (far_escaping hd).2.1).1 n) hx hy
      (low_diameter hs hc hd n u hu)
  obtain ⟨x,_,hx⟩ := converges_of_subsingleton (isCompact_closedBall _ _)
    (low_compact hs hc hu hd) he
  exact ⟨x,hx⟩

end LeanLibrary.FarLanding
