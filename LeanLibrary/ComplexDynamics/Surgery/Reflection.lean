module

public import LeanLibrary.ComplexDynamics.Surgery.Glue
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Result

/-! Reflection of a holomorphic logarithm given only a vanishing real trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

open LeanLibrary.CollarLaurent LeanLibrary.ReflectedParts LeanLibrary.ConjugateTraces

theorem real_trace_constant (hq : AnalyticOnNhd ℂ q unitBall)
    (ht : ZeroTrace (fun z => (q z).re)) :
    ∃ c : ℂ, c.re = 0 ∧ ∀ z ∈ unitBall, q z = c := by
  rcases open_projection hq Complex.isOpenMap_re with ⟨c,hc⟩|h
  · have hh := ht 1 (norm_one)
    have h₀ : (1:ℂ) ∈ closure unitBall := by
      rw [unitBall,closure_ball _ one_pos.ne',mem_closedBall_zero_iff,norm_one]
    have : (𝓝[unitBall] (1:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h₀
    exact ⟨c,tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun z hz => congrArg Complex.re (hc z hz).symm)) hh,hc⟩
  have hh := trace_no_open (trace_continuous
    (Complex.continuous_re.comp_continuousOn hq.continuousOn) ht) h
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp h _ (mem_image_of_mem _
    (show (0:ℂ) ∈ unitBall from mem_ball_self one_pos))
  have hz : (Complex.re ∘ q) 0 = 0 := hh _ (mem_ball_self one_pos)
  rw [hz] at hB
  obtain ⟨z,hz',he⟩ := hB (show r/2 ∈ ball (0:ℝ) r from mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos (half_pos hr)]; exact half_lt_self hr))
  exact False.elim ((half_pos hr).ne (he.symm.trans (hh z hz')).symm)

theorem reflect_real (hr : 0 < r) (ht : r < 1) (hq : AnalyticOnNhd ℂ q (outerBand r))
    (hl : Tendsto (fun z => (q z).re) rim (𝓝 0)) :
    ∃ Q : ℂ → ℂ, EqOn q Q (outerBand r) ∧
      (∀ z : ℂ, ‖z‖ = 1 → AnalyticAt ℂ Q z ∧ (Q z).re = 0) := by
  obtain ⟨P,N,h⟩ := split_collar hr ht hq.differentiableOn
  have hm := mirror_across h
  have ha : AnalyticOnNhd ℂ (P + mirrorPart N) unitBall :=
    fun z hz => (h.inner z hz).add (hm z (ball_subset_closedBall hz))
  have he : ZeroTrace (fun z => ((P + mirrorPart N) z).re) := by
    intro w hw
    have hh : w ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr hw.le
    have hw' : w ∈ (closedBall (0:ℂ) r)ᶜ := mt mem_closedBall_zero_iff.mp (by linarith)
    have ht' : Tendsto (fun z => (mirrorPart N z).re - (N z).re) (𝓝 w) (𝓝 0) := by
      have h' := ((Complex.continuous_re.tendsto _).comp (hm w hh).continuousAt.tendsto).sub
        ((Complex.continuous_re.tendsto _).comp (h.outer w hw').continuousAt.tendsto)
      simpa only [comp_def,mirror_at_unit N hw,Complex.conj_re,sub_self] using h'
    have hm' : 𝓝[unitBall] w ≤ rim := by
      refine map_le_iff_le_comap.mp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
      · simpa only [hw] using ((continuous_norm.tendsto w).mono_left
          (nhdsWithin_le_nhds (s:=unitBall)))
      · exact eventually_mem_nhdsWithin.mono fun _ hz => mem_ball_zero_iff.mp hz
    have hh' := (hl.mono_left hm').add (ht'.mono_left nhdsWithin_le_nhds)
    rw [add_zero] at hh'
    refine hh'.congr' ?_
    filter_upwards [hm' (rim_norm.eventually (lt_mem_nhds ht)),eventually_mem_nhdsWithin] with z hz hz'
    rw [h.sum z ⟨hz,mem_ball_zero_iff.mp hz'⟩,Pi.add_apply,Complex.add_re,Complex.add_re]
    ring
  obtain ⟨c,hc,hc'⟩ := real_trace_constant ha he
  refine ⟨fun z => c - mirrorPart N z + N z,?_,?_⟩
  · intro z hz
    rw [h.sum z hz,← hc' z (mem_ball_zero_iff.mpr hz.2),Pi.add_apply]
    simp
  · intro z hz
    have h₁ := hm z (mem_closedBall_zero_iff.mpr hz.le)
    have h₂ := h.outer z (mt mem_closedBall_zero_iff.mp (by linarith))
    exact ⟨(analyticAt_const.sub h₁).add h₂,by simp [mirror_at_unit _ hz,hc]⟩

end LeanLibrary.Surgery
