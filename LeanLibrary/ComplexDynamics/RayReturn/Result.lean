module

public import LeanLibrary.ComplexDynamics.RayReturn.Scale
public import LeanLibrary.ComplexDynamics.RayReturn.First
public import LeanLibrary.ComplexDynamics.RayReturn.Multiple
public import LeanLibrary.ComplexDynamics.RayReturn.Fixed
public import LeanLibrary.ComplexDynamics.RayReturn.Exterior
public import LeanLibrary.ComplexDynamics.RayReturn.Punctured
public import LeanLibrary.ComplexDynamics.RayReturn.Return

public section
noncomputable section

namespace LeanLibrary.RayReturn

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
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission

variable {g : ℂ → ℂ} {c x u : ℂ} {p m : ℕ}

theorem ray_return_bound (h : ExteriorChart c g) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) (hm : 2 ≤ m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(quadraticMap c)^[p] (dynRay g u t) - dynRay g u t‖ ≤
      probeCost (2^p) * ‖((quadraticMap c)^[p])^[m] (dynRay g u t) - dynRay g u t‖ := by
  have hs := fun t (ht : 0 < t) => ray_step h.toExternalSeries hu he ht
  exact return_bound h hu (dyadic_scale hp) hm hs
    (fun _ ht => ray_steps (by positivity : 0 < (2 : ℝ)^p) hs m ht)

theorem punctured_limit (h : ExternalSeries c g) (hu : ‖u‖ = 1) (hx : Lands g u x) :
    Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) :=
  tendsto_landing_ne hx (landing_off_curve h hu hx)

end LeanLibrary.RayReturn
