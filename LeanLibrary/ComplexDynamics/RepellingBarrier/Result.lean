module

public import LeanLibrary.ComplexDynamics.RepellingBarrier.Slope
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Expand
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Radius
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Make
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Compact
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Open
public import LeanLibrary.ComplexDynamics.RepellingBarrier.Derivative

public section
noncomputable section

namespace LeanLibrary.RepellingBarrier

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

variable {f : ℂ → ℂ} {x c : ℂ} {ε r : ℝ} {p : ℕ}

theorem small_barrier (hf : f x = x) (hd : DifferentiableAt ℂ f x)
    (hr : 1 < ‖deriv f x‖) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ barrier f x r := by
  obtain ⟨R,hR,hl,hs⟩ := circle_in_punctured (repelling_slope hd hr) he
  exact ⟨R,hR,hl,barrier_of_expansion
    (fun z hz => point_expands hf (hs z hz).1 (hs z hz).2)⟩

theorem persistent_barrier (hf : IsPeriodicPt (quadraticMap c) p x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ᶠ d in 𝓝 c, barrier ((quadraticMap d)^[p]) x r := by
  obtain ⟨R,hR,hl,hs⟩ := small_barrier hf (iterate_differentiable p c x) hr he
  exact ⟨R,hR,hl,tube_open (c := c) (isCompact_sphere x R) (barrier_open p x R) hs⟩

end LeanLibrary.RepellingBarrier
