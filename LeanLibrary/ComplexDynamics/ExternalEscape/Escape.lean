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

theorem escape_from_pole {c z : ℂ} {g : ℂ → ℂ} (hp : tendsLarge g)
    (hd : ∀ n : ℕ, squareIter n z ∈ puncturedBall)
    (hl : Tendsto (fun n => squareIter n z) atTop (𝓝 0))
    (hi : ∀ n : ℕ, (quadraticMap c)^[n] (externalPoint g z) = externalPoint g (squareIter n z)) :
    externalPoint g z ∈ outside c := by
  -- BEGIN PROOF
  apply outside_criterion.mpr
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [hl.eventually (hp M)] with n hn
  rw [hi]
  exact (hn ((hd n).2)).le
  -- END PROOF

end LeanLibrary.ExternalEscape
