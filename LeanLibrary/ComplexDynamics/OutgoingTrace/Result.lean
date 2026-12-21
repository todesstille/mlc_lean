module

public import LeanLibrary.ComplexDynamics.OutgoingTrace.Values

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutgoingTrace — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingTrace
open LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

variable {m : ℕ} {A : Set ℂ} {Y : ℕ → ℂ → ℂ} {S T : ℂ → ℂ}

theorem converge (d : System F Y G U h A C H K m) (b : Normal F C B) (hi : Univalent F C) :
    ∃ f S, Limit F f C ∧ Trace f U h A C H K m S := by
  obtain ⟨s,f,hs,hf,hd⟩ := b.select
  obtain ⟨S,hS⟩ := (d.subseq hs).trace hf (hd hi)
  refine ⟨f,S,limit_of_selections hS.regular ?_,hS⟩
  intro p hp
  obtain ⟨t,g,ht,hg,he⟩ := (b.subseq hp.tendsto_atTop).select
  obtain ⟨T,hT⟩ := ((d.subseq hp.tendsto_atTop).subseq ht).trace hg (he (hi.subseq hp.tendsto_atTop))
  exact ⟨t,ht,g,hg,hS.unique hT d.injective d.marks⟩

/-- A single depth now pins every convergent reading at that point. -/
theorem reading_limit (d : System F Y G U h A C H K m) (b : Limit F f C)
    (e : Trace f U h A C H K m S) (hw : w ∈ sectionAt H)
    (hu : ∀ᶠ i in atTop, ‖u i - w‖ ≤ limitError K H w)
    (hp : ∀ᶠ i in atTop, follows (G i) A m (F i (u i-m)) (Y i w)) :
    Tendsto u atTop (𝓝 (S w)) := by
  by_contra hn
  obtain ⟨V,hV,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨t,ht,s,hs,hq⟩ :=
    ((isCompact_closedBall w (limitError K H w)).inter_right
      (isOpen_interior (s := V)).isClosed_compl).tendsto_subseq' (x := u)
      ((hf.and_eventually hu).mono fun _ hz =>
        ⟨mem_closedBall_iff_norm.mpr hz.2,fun hx => hz.1 (interior_subset hx)⟩)
  have he := d.right_room hw (mem_closedBall_iff_norm.mp ht.1) le_rfl
  have he' := d.right_room hw (e.decay w hw) le_rfl
  have hd := d.subseq hs.tendsto_atTop
  have h₀ := limit_follows hd.closed hd.physical (hs.tendsto_atTop.eventually hp)
    ((b.joint _ he).eval hs.tendsto_atTop (hq.sub_const (m:ℂ))) (hd.incoming w hw)
  have hx := e.injective he he' (h₀.unique (e.returns w hw m le_rfl) d.injective)
  exact ht.2 (by rw [sub_left_inj.mp hx];exact mem_interior_iff_mem_nhds.mpr hV)

end LeanLibrary.OutgoingTrace
