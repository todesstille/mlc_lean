module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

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

theorem green_limit {g : ℂ → ℂ} {c z : ℂ} (hl : Tendsto (smallTerm g z) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, (quadraticPoly c).greenApprox n (externalPoint g z) =
      smallTerm g z n - Real.log ‖z‖) :
    potential c (externalPoint g z) = -Real.log ‖z‖ := by
  -- BEGIN PROOF
  have he' : (fun n => (quadraticPoly c).greenApprox n (externalPoint g z)) =ᶠ[atTop]
      (fun n => smallTerm g z n - Real.log ‖z‖) := he
  have ht := (hl.sub_const (Real.log ‖z‖)).congr' he'.symm
  rw [zero_sub] at ht
  exact Polynomial.dynamicalGreen_eq_of_tendsto ht
  -- END PROOF

end LeanLibrary.ExternalPotential
