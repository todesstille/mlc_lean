module

public import LeanLibrary.ComplexDynamics.SheetBoundaryIntegral.Telescoping

/-! SheetBoundaryIntegral — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetBoundaryIntegral

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

open LeanLibrary.PolygonCorrespondence
open LeanLibrary.PhysicalSquareSum
variable {r : Bool → ℕ → ℝ} {s : Bool → ℝ}

open LeanLibrary.DyadicContours

open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect

variable {α : ℚ} {z c M : ℂ} {p : ℕ} {V B : ℂ → ℂ} {i : Family c p M V (seriesAt c)}
variable {P Q : ℝ} {E : ℂ → ℂ →L[ℝ] ℂ}

theorem finite_sum (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hr : ∀ k, ∀ w ∈ layer k, dist (D w) v ≤
      34 * ModelLayers.sum (osc D) k (SheetTurns.length P))
    (hs : Summable (WindowProducts.product N P r s t D)) (n : ℕ) :
    ‖sidesAt F D v n + fixed F D v‖ ≤ 34 * ∑' k, WindowProducts.product N P r s t D k := by
  have he (k : ℕ) : ‖row F D v k‖ ≤ 34*WindowProducts.product N P r s t D k := by
    refine (row_bound ha hf hn hm hc (hr k)).trans (le_of_eq ?_)
    unfold WindowProducts.product
    ring
  have hn' (k : ℕ) : 0 ≤ WindowProducts.product N P r s t D k := by
    have := (norm_nonneg _).trans (he k)
    linarith
  rw [rows ha hf v n]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun k _ => hn' k)) (by norm_num)

/-- A single-cell estimate, including the factor two from dbar. Both
areas are those entering the disjoint-sheet summation. -/
theorem estimate (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hb : Formula α z i B) (hf : Continuous F)
    (hw : HasWeakFDerivOn volume ⊤ F E) (hn : 2 ≤ N) (hm : Mark T N)
    (hd : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ branch i) K r s t) :
    2*‖∫ z in domain i, bar E z‖ ≤
      WindowProducts.factor * (√(N:ℝ)*P) * √(area K * area (domain i)) := by
  have ha := (sheet i).analytic
  have hi := (sheet i).injective (slit_injective (chosen_chart hc))
  obtain ⟨_,_,ht,hr⟩ := ModelSquareSum.estimate h hc hp hb
  obtain ⟨hs,he⟩ := WindowProducts.estimate h hc hp hp' hb hd (by omega : 1 ≤ N)
  have hy : IntegrableOn (bar E) (domain i) :=
    ((bar_local hw).integrableOn_isCompact hb.bounded.isCompact_closure).mono_set subset_closure
  have hg : HasWeakConjWirtingerDerivOn volume ⊤ F (bar E) := by
    refine hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv (Eventually.of_forall (fun x => ?_))
    simp [bar,Complex.real_smul,mul_add]
  have hl := VanishingCrosscut.limit ha hi hf hg hy ht hr
  have hu := le_of_tendsto hl.norm (Eventually.of_forall (finite_sum ha hf hn hm hd hr hs))
  rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_ofNat] at hu
  exact hu.trans he

end LeanLibrary.SheetBoundaryIntegral
