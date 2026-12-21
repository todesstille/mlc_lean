module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem external_iterate {c z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall)
    (hd : ∀ n : ℕ, squareIter n z ∈ puncturedBall)
    (hs : ∀ n : ℕ, squareIter (n+1) z = (squareIter n z)^2) (n : ℕ) :
    (quadraticMap c)^[n] (externalPoint g z) = externalPoint g (squareIter n z) := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [squareIter]
  | succ n ih =>
    rw [iterate_succ_apply', ih, boettcher_equation h (hd n), hs n]
  -- END PROOF

end LeanLibrary.ExternalEscape
