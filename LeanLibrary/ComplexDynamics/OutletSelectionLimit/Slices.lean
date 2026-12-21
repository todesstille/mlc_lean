module

public import LeanLibrary.ComplexDynamics.OutletSelectionLimit.Cap

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutletSelectionLimit — Slices. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

def sliceAt (C : ℝ) (n : ℕ) := {w : ℂ | C-((n:ℝ)+1) < w.re ∧ w.re < C}

theorem flip_maps (C : ℝ) (n : ℕ) : MapsTo (flipAt C) (slab n) (sliceAt C n) := by
  intro z hz
  simp only [sliceAt,flipAt,mem_ofPred_eq,sub_re,ofReal_re]
  constructor <;> linarith [hz.1,hz.2]

theorem flip_analytic (C : ℝ) (z : ℂ) : AnalyticAt ℂ (flipAt C) z :=
  analyticAt_const.sub analyticAt_id

structure Limit (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (C : ℝ) : Prop where
  regular : AnalyticOnNhd ℂ g (outlet C)
  joint : ∀ z ∈ outlet C, Joint F z (g z)

theorem Limit.subseq (d : Limit F g C) (hs : Tendsto σ atTop atTop) :
    Limit (F ∘ σ) g C := by
  refine ⟨d.regular,fun _ hz => JointTransit.joint (f := F ∘ σ)
    (fun _ hp => (d.joint _ hz).eval hs hp)⟩

theorem Limit.local_limit (d : Limit F g C) : TendstoLocallyUniformlyOn F g atTop (outlet C) :=
  (joint_iff (outlet_open C) d.regular.continuousOn).mp d.joint

theorem select_slices (ha : ∀ n, AnalyticOnNhd ℂ (F n) (sliceAt C n))
    (hb : ∀ n, ∀ z ∈ sliceAt C n, ‖F n z‖ ≤ B) :
    ∃ σ : ℕ → ℕ, ∃ g : ℂ → ℂ, StrictMono σ ∧ Limit (F ∘ σ) g C ∧
      ((∀ᶠ n in atTop, InjOn (F n) (sliceAt C n)) → dichotomy g (outlet C)) := by
  let G (n : ℕ) := F n ∘ flipAt C
  have hd (n : ℕ) : AnalyticOnNhd ℂ (G n) (slab n) :=
    (ha n).comp (fun z _ => flip_analytic C z) (flip_maps C n)
  obtain ⟨s,g,hs,hg,hu,hi⟩ := select_right hd (B := B) (fun n _ hz => hb n _ (flip_maps C n hz))
  refine ⟨s,g ∘ flipAt C,hs,⟨hg.comp (fun z _ => flip_analytic C z) (fun _ hz => flip_in hz),?_⟩,?_⟩
  · intro z hz
    apply JointTransit.joint (f := F ∘ s)
    intro p hp
    have hh := (hu _ (flip_in hz)).eval (u := id) tendsto_id
      ((flip_analytic C _).continuousAt.tendsto.comp hp)
    simpa only [Function.comp_def,G,id_eq,flip_twice] using hh
  intro hf
  rcases hi (hf.mono fun n hn => hn.comp (flip_inj C).injOn (flip_maps C n)) with h|⟨b,h⟩
  · exact Or.inl (h.comp (flip_inj C).injOn (fun _ hz => flip_in hz))
  exact Or.inr ⟨b,fun _ hz => h _ (flip_in hz)⟩

end LeanLibrary.OutletSelectionLimit
