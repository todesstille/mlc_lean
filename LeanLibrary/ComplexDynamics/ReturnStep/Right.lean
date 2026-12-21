module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem after_exit {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {y : ℂ} (hk : 0 < k) (hc : Crossing P k y) :
    P.width ≤ (P.coord y).re + k := by
  -- BEGIN PROOF
  by_contra! h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hw : P.coord y + (k : ℂ) ∈ band P.width := by
    change 0 < (P.coord y + (k : ℂ)).re ∧ (P.coord y + (k : ℂ)).re < P.width
    rw [Complex.add_re, Complex.natCast_re]
    exact ⟨by linarith [hc.right], h⟩
  have he := congrArg Complex.re ((strip_orbit P hc.start hw).2 k le_rfl)
  rw [Complex.add_re, Complex.natCast_re] at he
  linarith [hc.finish.2.2, hc.right]
  -- END PROOF

end LeanLibrary.ReturnStep
