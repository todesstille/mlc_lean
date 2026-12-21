module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Cauchy
public import LeanLibrary.ComplexDynamics.ExternalContraction.Chord
public import LeanLibrary.ComplexDynamics.ExternalContraction.Real
public import LeanLibrary.ComplexDynamics.ExternalContraction.Sum
public import LeanLibrary.ComplexDynamics.ExternalContraction.Domain
public import LeanLibrary.ComplexDynamics.ExternalContraction.Difference
public import LeanLibrary.ComplexDynamics.ExternalContraction.Start
public import LeanLibrary.ComplexDynamics.ExternalContraction.Divide
public import LeanLibrary.ComplexDynamics.ExternalContraction.Induction
public import LeanLibrary.ComplexDynamics.ExternalContraction.Limit
public import LeanLibrary.ComplexDynamics.ExternalContraction.Shift

public section
noncomputable section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

variable {c z : ℂ} {F : ℕ → ℂ → ℂ}

theorem real_near (hc : RootChain c F) (n : ℕ) (hz : z ∈ seedDisk) :
    3/4 ≤ (F n z).re :=
  approx_real (hc.valid n).start (approx_origin (hc.valid n)
    (fun _ hw => approx_derivative (hc.valid n) hw) hz)

theorem contraction (hc : RootChain c F) (n : ℕ) (hz : z ∈ seedDisk) :
    ‖F (n+1) z - F n z‖ ≤ neighborBound n := by
  refine uniform_neighbors (F := F)
    (fun _ hv => neighbor_zero hc (seed_invariant hv).1) ?_
    (fun _ hv => (seed_invariant hv).2) n z hz
  intro i w hw ht
  exact neighbor_decay (neighbor_sum (real_near hc (i+2) hw) (real_near hc (i+1) hw))
    (neighbor_identity hc i (seed_invariant hw).1) ht

end LeanLibrary.ExternalContraction
