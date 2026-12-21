module

public import LeanLibrary.ComplexDynamics.ReturnOrder.Winding

/-! Simple zero of the cylinder chart from the direction of the lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnOrder

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable {Q : Label → ℂ → ℂ}

/-- On arbitrarily high horizontal intervals the lift increments by one. -/
def Positive (s : ℂ) (Q : Label → ℂ → ℂ) : Prop :=
  ∃ᶠ h : ℝ in atTop, ∃ Y : ℝ → ℂ, ContinuousOn Y (Set.Icc 1 2) ∧ Y 2 = Y 1 + 1 ∧
    ∀ t ∈ Set.Icc (1:ℝ) 2, Q .a (level s h t) = cylinder s (Y t)

theorem simple (a : Atlas s Q) (hp : Positive s Q) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), descend s Q z = model z * G z := by
  obtain ⟨n,G,hG,hn,he⟩ := model_power a
  obtain ⟨B,hB⟩ := log_factor hG hn
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ collar ∧ ContinuousAt B z ∧
      descend s Q z = model z^n * Complex.exp (B z) := by
    filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds hB,
      mem_nhdsWithin_of_mem_nhds (collar_open.mem_nhds collar_zero)] with z hz ht hm
    exact ⟨hm,ht.1,by rw [ht.2,hz]⟩
  obtain ⟨h,⟨Y,hY,hY',hY''⟩,ht,hc⟩ :=
    (hp.and_eventually ((eventually_ge_atTop (0:ℝ)).and (circles_near a.sign hh))).exists
  have ho : n = 1 := by
    apply winding_eq a.sign hY hY' (fun t h => (hc t h).2.1) _ ht
    intro t ht'
    rw [← hY'' t ht',← (hc t ht').2.2]
    exact (a.represent (level_cell a.sign ht ht') (hc t ht').1 rfl).symm
  exact ⟨G,hG,hn,by simpa [ho] using he⟩

theorem positive (d : Charts f S A j g G H) (hs : Sign s) (hr : Repelling f g Ψ) :
    Positive s (shadow j g G H Ψ s) := by
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (2:ℝ)] with h hh
  have ht : 0 ≤ h := by linarith
  let Y (t : ℝ) := Ψ (lift j g G H s .a (level s h t))
  have hm := fun {t : ℝ} (ht' : t ∈ Set.Icc 1 2) => level_cell hs ht ht'
  refine ⟨Y,hr.analytic.continuousOn.comp
    ((continuous_lift d hs .a).comp (show Continuous (level s h) by unfold level;fun_prop).continuousOn
      (fun _ hx => hm hx)) (fun _ hx => lift_mem d hs (hm hx)),?_,fun _ _ => rfl⟩
  have h1 := hm (by norm_num : (1:ℝ) ∈ Set.Icc 1 2)
  have h2 := hm (by norm_num : (2:ℝ) ∈ Set.Icc 1 2)
  have ha (t : ℝ) : 2 < s.re*(level s h t).im := by rw [(parts hs h t).2];exact hh
  have he : lift j g G H s .a (level s h 1) = g (lift j g G H s .a (level s h 2)) := by
    rw [high_lift d hs h1.1 (ha _),high_lift d hs h2.1 (ha _),closed]
    exact entry_add d hs h1.1 (by rw [← closed];exact h2.1) (ha _)
  unfold Y
  rw [he,hr.equation _ (lift_mem d hs h2),sub_add_cancel]

/-- The extension takes zero to zero. -/
def filled (s : ℂ) (Q : Label → ℂ → ℂ) := update (descend s Q) 0 0

theorem filled_zero : filled s Q 0 = 0 := by simp [filled]

theorem filled_eq (hz : z ≠ 0) : filled s Q z = descend s Q z := update_of_ne hz _ _

theorem extension (a : Atlas s Q) (hp : Positive s Q) :
    AnalyticOnNhd ℂ (filled s Q) collar ∧ InjOn (filled s Q) collar ∧
    deriv (filled s Q) 0 ≠ 0 := by
  obtain ⟨G,hG,h0,he⟩ := simple a hp
  have ha : AnalyticOnNhd ℂ (filled s Q) collar := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      have hm : AnalyticAt ℂ model 0 :=
        analyticAt_id.mul ((analyticAt_const.add analyticAt_id).pow 2)
      apply (hm.mul hG).congr
      filter_upwards [eventually_nhdsWithin_iff.mp he] with z h
      by_cases hn : z = 0
      · simp [hn,model,filled_zero]
      rw [filled_eq hn,h hn];rfl
    apply (a.analytic _ ⟨hz,hn⟩).congr
    filter_upwards [eventually_ne_nhds hn] with _ hx using (filled_eq hx).symm
  have hi : InjOn (filled s Q) collar := by
    intro x hx y hy h
    by_cases hn : x = 0
    · subst x
      by_contra ht
      rw [filled_zero,filled_eq (Ne.symm ht)] at h
      exact a.ne ⟨hy,Ne.symm ht⟩ h.symm
    rw [filled_eq hn] at h
    by_cases ht : y = 0
    · rw [ht,filled_zero] at h
      exact (a.ne ⟨hx,hn⟩ h).elim
    rw [filled_eq ht] at h
    exact a.inj ⟨hx,hn⟩ ⟨hy,ht⟩ h
  exact ⟨ha,hi,(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha _ collar_zero)).mp
    ⟨_,collar_open.mem_nhds collar_zero,hi⟩⟩

end LeanLibrary.ReturnOrder
