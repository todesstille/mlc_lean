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

theorem square_succ (n : ℕ) (z : ℂ) : squareIter (n+1) z = (squareIter n z)^2 := by
  -- BEGIN PROOF
  simp only [squareIter, pow_succ (2 : ℕ) n, pow_mul]
  -- END PROOF

end LeanLibrary.ExternalEscape
