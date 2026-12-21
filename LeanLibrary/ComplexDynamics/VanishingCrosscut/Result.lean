module

public import LeanLibrary.ComplexDynamics.VanishingCrosscut.Chord

/-! VanishingCrosscut — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.VanishingCrosscut

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
variable {n m : ℕ} {a b d l x y R : ℝ} {D F : ℂ → ℂ} {g : ℝ → ℝ} {v u : ℂ} {γ : ℝ → ℂ}

open LeanLibrary.CorrectedContours

theorem vanishes (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hf : Continuous F) {r : ℕ → ℝ} (ht : Tendsto r atTop (𝓝 0))
    (hr : ∀ k, ∀ w ∈ layer k, dist (D w) v ≤ r k) :
    Tendsto (moving F D v) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall v 1).exists_bound_of_continuousOn hf.continuousOn
  have he := (ht.const_mul (8704:ℝ)).const_mul (3*K)
  rw [mul_zero,mul_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hk
  have hp := level_pos k
  refine closing (by linarith) ?_ ?_ (fun _ hy => speed ha hi (hr k) hy)
  · intro y hy
    exact hK _ (mem_closedBall.mpr ((hr k _ (on_cut hy)).trans (le_of_lt hk)))
  · intro y hy
    have hh := hr k _ (on_cut hy)
    exact hh.trans (by linarith [dist_nonneg.trans hh])

theorem sum_limit {g' : ℕ → ℝ} (ht : Tendsto g' atTop (𝓝 (0:ℝ))) (m : ℕ) :
    Tendsto (fun k : ℕ => 34*ModelLayers.sum g' k m) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (f:=fun i k => g' (k+i)) (a:=fun _ => (0:ℝ))
    (Finset.range m) (fun i _ => ht.comp (tendsto_add_atTop_nat i))
  simpa only [ModelLayers.sum,Finset.sum_const_zero,mul_zero] using hh.const_mul (34:ℝ)

/-- The ordinary finite window suffices both to drop the cut and to bound
the endpoint increments. No extra assumption at the tip is needed. -/
theorem limit (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hf : Continuous F) {G : ℂ → ℂ} (hg : HasWeakConjWirtingerDerivOn volume ⊤ F G)
    (hint : IntegrableOn G (D '' LeanLibrary.SquaringPolygon.polygon))
    (ht : Tendsto (osc D) atTop (𝓝 0))
    (hr : ∀ k, ∀ w ∈ layer k, dist (D w) v ≤ 34*ModelLayers.sum (osc D) k m) :
    Tendsto (fun n => sidesAt F D v n + fixed F D v) atTop
      (𝓝 (2*I*∫ z in D '' LeanLibrary.SquaringPolygon.polygon, G z)) := by
  have he := (PolygonTruncation.limit ha hi hf hg hint).add
    (vanishes ha hi hf (sum_limit ht m) hr)
  rw [add_zero] at he
  exact he.congr (fun n => by rw [outline_eq ha hf v,sub_add_cancel])

end LeanLibrary.VanishingCrosscut
