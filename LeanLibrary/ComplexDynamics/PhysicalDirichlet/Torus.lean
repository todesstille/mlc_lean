module

public import LeanLibrary.ComplexDynamics.PhysicalDirichlet.Cell

/-! PhysicalDirichlet — Torus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalDirichlet

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

open LeanLibrary.MarkedLogTransfer LeanLibrary.PeriodExtension LeanLibrary.PeriodIntegrals
open LeanLibrary.DirichletReplacement LeanLibrary.TileMeans
variable {ι : Type*} {D : ι → Set ℂ} {M L : ℂ} {B : ℝ} {E : ℂ → ℂ →L[ℝ] ℂ}

theorem extension [Countable ι] (hL : 0 < L.re) (hM : 0 < M.re)
    (hd : Deck F L M) (he : HasWeakFDerivOn volume ⊤ F E)
    (hs : Separate L D) (hb : ∀ i, Bornology.IsBounded (D i))
    (hu : Supported L D (bar E)) (hc : Budget F D (B*M.re)) : Pair L M (B/Real.pi) := by
  obtain ⟨e,hsum,ht,hc⟩ := hc
  have hm (i : ι) : MeasurableSet (D i) := by
    obtain ⟨_,_,_,_,hf,_⟩ := hc i
    exact hf.target.measurableSet
  have hh (i : ι) : 0 ≤ e i ∧ ‖∫ z in D i, bar E z‖ ≤ √(e i/2 * area (D i)) := by
    obtain ⟨_,_,_,_,hf,hg,hk⟩ := hc i
    exact single hf (hb i) he hg hk
  obtain ⟨hp,hq⟩ := exact_mean hL hd he
  have hi := integral_sum hs hL hp (local_on (bar_local he) (tile_bounded _))
    hm (fun i => local_on (bar_local he) (hb i)) hu
  rw [hq] at hi
  have hB := (tsum_nonneg (fun i => (hh i).1)).trans ht
  apply square hL hM (nonneg_of_mul_nonneg_left hB hM)
  have hv : Summable (fun i => e i/2) ∧ ∑' i, e i/2 ≤ B*M.re/2 :=
    ⟨hsum.div_const _,by rw [tsum_div_const]; gcongr⟩
  simpa only [one_mul] using sum_cost (fun i => div_nonneg (hh i).1 (by norm_num : (0:ℝ) ≤ 2))
    (fun i => area_nonneg (D i)) hv (hs.area_bound hL hm) zero_le_one hi
    (fun i => by rw [one_mul]; exact (hh i).2)

end LeanLibrary.PhysicalDirichlet
