module

public import LeanLibrary.ComplexDynamics.Tuning.ProductImage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Local changes of coordinates for finite iterates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

/-- Inverse germ in the dynamic variable, simultaneously for nearby
parameters. Only joint continuity is needed. -/
structure Branch (F G : ℂ → ℂ → ℂ) (c z : ℂ) : Prop where
  forward : ContinuousAt (uncurry F) (c,z)
  left : ∀ᶠ q : ℂ × ℂ in 𝓝 (c,z), G q.1 (F q.1 q.2) = q.2
  right : ∀ᶠ q : ℂ × ℂ in 𝓝 (c,F c z), ContinuousAt (uncurry G) q ∧ F q.1 (G q.1 q.2) = q.2

def InvertibleNear (F : ℂ → ℂ → ℂ) (c z : ℂ) : Prop := ∃ G, Branch F G c z

theorem InvertibleNear.comp {A : ℂ → ℂ → ℂ}
    (h : InvertibleNear F c z) (h' : InvertibleNear A c (F c z)) :
    InvertibleNear (fun t => A t ∘ F t) c z := by
  obtain ⟨G,h⟩ := h
  obtain ⟨H,h'⟩ := h'
  have hf : ContinuousAt (fun p : ℂ × ℂ => (p.1,F p.1 p.2)) (c,z) :=
    continuousAt_fst.prodMk h.forward
  have hh : ContinuousAt (fun p : ℂ × ℂ => (p.1,H p.1 p.2)) (c,A c (F c z)) :=
    continuousAt_fst.prodMk h'.right.self_of_nhds.1
  refine ⟨fun t => G t ∘ H t, h'.forward.comp_of_eq hf rfl,?_,?_⟩
  · filter_upwards [h.left,hf.eventually h'.left] with p hp hp'
    exact (congrArg (G p.1) hp').trans hp
  have hl : Tendsto (fun p : ℂ × ℂ => (p.1,H p.1 p.2)) (𝓝 (c,A c (F c z))) (𝓝 (c,F c z)) := by
    simpa only [h'.left.self_of_nhds] using hh.tendsto
  filter_upwards [h'.right,hl.eventually h.right] with p hp hp'
  exact ⟨hp'.1.comp_of_eq (continuousAt_fst.prodMk hp.1) rfl, (congrArg (A p.1) hp'.2).trans hp.2⟩

open scoped Classical in
/-- Prefer the unique nearest solution. The selection away from
neighborhoods where such a solution exists does not enter the proof. -/
def nearLift (F G : ℂ → ℂ → ℂ) (t z : ℂ) :=
  if h : ∃ w, F t w = G t z ∧ ∀ u, F t u = G t z → dist u z ≤ dist w z → w = u
    then h.choose else z

theorem nearLift_eq (he : F t x = G t z)
    (hu : ∀ u, F t u = G t z → dist u z ≤ dist x z → x = u) : nearLift F G t z = x := by
  have hh : ∃ w, F t w = G t z ∧ ∀ u, F t u = G t z → dist u z ≤ dist w z → w = u :=
    ⟨x,he,hu⟩
  rw [nearLift,dite_eq_left hh]
  rcases le_total (dist x z) (dist hh.choose z) with h|h
  · exact hh.choose_spec.2 x he h
  exact (hu _ hh.choose_spec.1 h).symm

theorem nearLift_id (he : F t z = G t z) : nearLift F G t z = z := by
  apply nearLift_eq he
  intro u _ hu
  simpa [eq_comm] using hu

theorem lifts_regular (he : G c z = F c z) (hi : InvertibleNear F c z)
    (hg : ∀ᶠ p in 𝓝 (c,z), ContinuousAt (uncurry G) p) :
    ∀ᶠ p in 𝓝 (c,z), ContinuousAt (nearLift F G p.1) p.2 ∧
      F p.1 (nearLift F G p.1 p.2) = G p.1 p.2 := by
  obtain ⟨H,h⟩ := hi
  let Y (p : ℂ × ℂ) := (p.1,G p.1 p.2)
  have hy : Tendsto Y (𝓝 (c,z)) (𝓝 (c,F c z)) := by
    rw [← he]
    exact (continuousAt_fst.prodMk hg.self_of_nhds).tendsto
  have hh : Tendsto (uncurry H ∘ Y) (𝓝 (c,z)) (𝓝 z) := by
    have hu := h.right.self_of_nhds.1.tendsto.comp hy
    rwa [show uncurry H (c,F c z) = z from h.left.self_of_nhds] at hu
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp h.left
  have ht : Tendsto (@Prod.snd ℂ ℂ) (𝓝 (c,z)) (𝓝 z) := continuous_snd.tendsto _
  have heq : uncurry (nearLift F G) =ᶠ[𝓝 (c,z)] uncurry H ∘ Y := by
    filter_upwards [hy.eventually h.right,ball_mem_nhds (c,z) hr,
      (hh.dist ht).eventually (gt_mem_nhds
        (show dist z z < r/2 by simpa using half_pos hr)),
      ht.eventually (ball_mem_nhds z (half_pos hr))] with p hp hp' h1 h2
    apply nearLift_eq hp.2
    intro w hw hd
    have hw' : (p.1,w) ∈ ball (c,z) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨by rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp'; exact hp'.1,
        (dist_triangle w p.2 z).trans_lt ((add_lt_add (hd.trans_lt h1)
          (mem_ball.mp h2)).trans_eq (add_halves r))⟩
    exact (congrArg (H p.1) hw.symm).trans (hb _ hw')
  filter_upwards [heq.eventuallyEq_nhds,hy.eventually h.right,hg] with p hp hp' hcp
  have hc : ContinuousAt (uncurry (nearLift F G)) p :=
    (hp'.1.comp (show ContinuousAt Y p from continuousAt_fst.prodMk hcp)).congr hp.symm
  exact ⟨hc.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl,
    (congrArg (F p.1) hp.eq_of_nhds).trans hp'.2⟩

theorem lifts_identical (he : uncurry F =ᶠ[𝓝 (c,z)] uncurry G) :
    ∀ᶠ p in 𝓝 (c,z), ContinuousAt (nearLift F G p.1) p.2 ∧
      F p.1 (nearLift F G p.1 p.2) = G p.1 p.2 := by
  filter_upwards [he.eventuallyEq_nhds] with p hp
  have hh : nearLift F G p.1 =ᶠ[𝓝 p.2] id :=
    ((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun x => (p.1,x)) p.2).eventually hp).mono fun _ h => nearLift_id h
  exact ⟨continuousAt_id.congr hh.symm,by rw [hh.eq_of_nhds]; exact hp.eq_of_nhds⟩

theorem finite_lift (hb : IsCompact B) (he : F c = G c)
    (hi : ∀ z ∈ B, (uncurry F =ᶠ[𝓝 (c,z)] uncurry G) ∨ InvertibleNear F c z)
    (hg : ∀ z ∈ B, ∀ᶠ p in 𝓝 (c,z), ContinuousAt (uncurry G) p)
    (ho : ∀ᶠ t in 𝓝 c, EqOn (F t) (G t) Bᶜ) :
    ∀ᶠ t in 𝓝 c, ∃ l : ℂ → ℂ, Continuous l ∧ EqOn l id Bᶜ ∧ F t ∘ l = G t := by
  have h : ∀ᶠ t in 𝓝 c, ∀ z ∈ B,
      ContinuousAt (nearLift F G t) z ∧ F t (nearLift F G t z) = G t z := by
    apply compact_uniform (P:=fun p => ContinuousAt (nearLift F G p.1) p.2 ∧
      F p.1 (nearLift F G p.1 p.2) = G p.1 p.2) hb
    intro z hz
    exact (hi z hz).elim lifts_identical fun hh => lifts_regular (congrFun he.symm _) hh (hg z hz)
  filter_upwards [h,ho] with t ht ht'
  have hu : EqOn (nearLift F G t) id Bᶜ := fun _ hz => nearLift_id (ht' hz)
  refine ⟨_,continuous_iff_continuousAt.mpr ?_,hu,funext fun z => ?_⟩
  · intro z
    by_cases hz : z ∈ B
    · exact (ht z hz).1
    exact continuousAt_id.congr (hu.eventuallyEq_of_mem (hb.isClosed.isOpen_compl.mem_nhds hz)).symm
  by_cases hz : z ∈ B
  · exact (ht z hz).2
  exact (congrArg (F t) (hu hz)).trans (ht' hz)

end Variation

end LeanLibrary.Tuning
