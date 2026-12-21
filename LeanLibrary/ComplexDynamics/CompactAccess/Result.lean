module

public import LeanLibrary.ComplexDynamics.CompactAccess.Away
public import LeanLibrary.ComplexDynamics.CompactAccess.Product
public import LeanLibrary.ComplexDynamics.CompactAccess.Lower
public import LeanLibrary.ComplexDynamics.CompactAccess.Pull
public import LeanLibrary.ComplexDynamics.CompactAccess.Iterate
public import LeanLibrary.ComplexDynamics.CompactAccess.Separate
public import LeanLibrary.ComplexDynamics.CompactAccess.Commute

public section
noncomputable section

namespace LeanLibrary.CompactAccess

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle

variable {S : Set ℂ}

theorem separate_pairs (hk : IsCompact S) (hu : ∀ z ∈ S, ‖z‖ = 1)
    (hn : ∀ u ∈ S, ∀ v ∈ S, u ≠ -v) (hm : MapsTo (fun z : ℂ => z^2) S S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∀ᶠ n : ℕ in atTop, δ ≤ dist (squareIter n u) (squareIter n v) := by
  obtain ⟨r,hr,hg⟩ := antipodal_gap hk hn
  have hp := pull_estimate hr hu hg square_distance (fun _ _ => near_sum)
  exact ⟨r/2,half_pos hr,fun _ ha _ hb he => separate_eventually he (pull_powers hp hm ha hb)⟩

end LeanLibrary.CompactAccess
