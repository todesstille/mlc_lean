module

public import LeanLibrary.ComplexDynamics.CardioidPortrait.Monomial
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Zero
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Normalize
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Distinct
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Image
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Connected
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Closure
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Boundary

public section
noncomputable section

namespace LeanLibrary.CardioidPortrait

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions

variable {p : ℕ} {u v c x : ℂ}

theorem monomial_landing (hu : ‖u‖ = 1) : landsAt 0 u u⁻¹ :=
  zero_ray_tip hu monomial_series (monomial_limit hu)

theorem no_pair_in_cardioid (hc : c ∈ mainCardioid) (hp : 0 < p)
    (hu : periodicDirection p u) (hv : periodicDirection p v) (ht : together c u v) :
    u = v := by
  have he := interior_portrait (cardioid_connected cardioid_image)
    mainCardioid_subset_interior_mandelbrotSet hp hc zero_mem_mainCardioid
  exact distinct_zero (monomial_landing hu.1) (monomial_landing hv.1) ((he u v hu hv).mp ht)

theorem pair_on_boundary (hc : c ∈ closure mainCardioid) (hp : 0 < p)
    (hu : periodicDirection p u) (hv : periodicDirection p v) (hne : u ≠ v)
    (hl : landsAt c u x) (hk : landsAt c v x) :
    deriv ((quadraticMap c)^[p]) x = 1 := by
  obtain ⟨hm,hf⟩ := cardioid_limit hc
  rcases snail_for_ray (chosen_chart hm) hu.1 hp hu.2 hl with hr | he
  · have hs := persist_pair hm hp hu.1 hu.2 hl hv.1 hv.2 hk hr
    obtain ⟨d,hd,ht⟩ := (hf.and_eventually hs).exists
    exact (hne (no_pair_in_cardioid hd hp hu hv ht)).elim
  · exact he

end LeanLibrary.CardioidPortrait
