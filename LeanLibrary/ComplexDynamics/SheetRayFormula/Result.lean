module

public import LeanLibrary.ComplexDynamics.SheetRayFormula.Tail

/-! SheetRayFormula — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetRayFormula

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks
open LeanLibrary.QuadrantMotion LeanLibrary.QuadrantDisks
open LeanLibrary.BackwardProgress LeanLibrary.ZeroRayTurns LeanLibrary.FirstPhaseGeometry
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseDisks
variable {α : ℚ} {a c w u z β : ℂ} {P Q L X σ : ℝ} {G : ℂ → ℂ}

open LeanLibrary.OppositeLanding

open LeanLibrary.RegularPullbacks LeanLibrary.StabilizedBranches LeanLibrary.ExteriorSheets
open LeanLibrary.SheetEnds LeanLibrary.KoenigsGerms LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon
variable {p : ℕ} {M b : ℂ} {κ V B : ℂ → ℂ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SquaringPolygon
variable {s t : ℝ}

/-- The extension is holomorphic on the entire free disk. The clock
threshold is independent of the sheet, including the choice of lift. -/
structure Formula (α : ℚ) (z : ℂ) (i : Family c p M V (seriesAt c)) (B : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ B (source α z)
  injective : InjOn B (source α z)
  extendsTo : ContinuousOn (closeAt (branch i) (B 0)) (closure polygon)
  bounded : Bornology.IsBounded (domain i)
  equation : ∀ X, waitTime ≤ X*rate α z →
    branch i (axisPt X) = B (disk (1-z) (value c X))

theorem formula (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : minimum ≤ P)
    (hf : Disjoint (excluded α z) (orbitClosure c c))
    (hu : Disjoint (excluded α z) (orbitClosure c u))
    (hv : Linear ((quadraticMap c)^[p]) u b κ V) (hm : Complex.exp M = b)
    (i : Family c p M V (seriesAt c)) : ∃ B, Formula α z i B := by
  have ht := target_of_free h (depth_lt h hp) hf
  have hw := contains h (depth_lt h hp)
  have hl : Lands (seriesAt c) 1 (1-z) := (identify h hc) ▸ (beta_lands hc).1
  obtain ⟨D,hD,t,ht',ht'',_,he⟩ := continuation (chosen_chart hc) hl
    (critical_value hc) hv hm ht hw i (misses hu _)
  let B := D ∘ (fun v => -undo (1-z) v)
  refine ⟨B,fun v hv' => (hD.analytic _ (enters h hv')).comp (f := fun v => -undo (1-z) v) (undo_analytic h v hv'),
    (hD.injective (injOn_id _)).comp (undo_injective h) (enters h),?_,
    SheetEnds.bounded (chosen_chart hc) hl hw hD ht' he,?_⟩
  · rw [show B 0 = D (-(1-z)) by simp [B,undo]]
    exact closed (chosen_chart hc) hl hw hD ht' he
  intro X hx
  have hh : t ≤ SquaringPolygon.height := ht''.trans (by unfold SquaringPolygon.height;norm_num)
  rw [axisPt,on_segment (chosen_chart hc) (critical_value hc) hv hm hD ht' hh he (level_pos X)
    (tail h hc hp hx),show B = D ∘ (fun v => -undo (1-z) v) from rfl,comp_apply,(coordinates h hc hp hx).2]
  rfl

end LeanLibrary.SheetRayFormula
