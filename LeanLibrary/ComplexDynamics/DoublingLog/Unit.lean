module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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

theorem defect_exp {T : ℝ} {L j : ℂ → ℂ} (h : CollarMap T j)
    (he : ∀ z ∈ collar T, Complex.exp (L z) = j z / z)
    (z : ℂ) (hz : z ∈ collar (T/2)) :
    Complex.exp (defect L z) = 1 := by
  -- BEGIN PROOF
  obtain ⟨hz', hs⟩ := square_collar hz (depth_square z)
  have heq : Complex.exp (L (z ^ 2)) = (Complex.exp (L z)) ^ 2 := by
    rw [he _ hs, he _ hz', h.squares z hz', div_pow]
  rw [defect, Complex.exp_sub, two_mul, Complex.exp_add, ← pow_two, heq]
  exact div_self (pow_ne_zero 2 (Complex.exp_ne_zero _))
  -- END PROOF

end LeanLibrary.DoublingLog
