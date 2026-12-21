module

public import LeanLibrary.ComplexDynamics.OutletSelectionLimit.Result

public import Mathlib.Topology.Compactness.CountablyCompact

/-! Recover a unique chart and a pointwise upper trace from moving upper entries. -/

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

theorem iterates {v : ℕ → ℂ} (ha : IsClosed A) (hh : ∀ z ∈ A, Joint G z (h z))
    (p : ∀ᶠ i in atTop, follows (G i) A n (u i) (v i))
    (hu : Tendsto u atTop (𝓝 x)) (j : ℕ) (hj : j ≤ n) :
    Tendsto (fun i => (G i)^[j] (u i)) atTop (𝓝 (h^[j] x)) ∧ h^[j] x ∈ A := by
  induction j with
  | zero =>
    exact ⟨hu,ha.mem_of_tendsto hu (p.mono fun _ hi => hi.2 0 (Nat.zero_le n))⟩
  | succ j ih =>
    obtain ⟨ht,hx⟩ := ih (by omega)
    have ht' : Tendsto (fun i => (G i)^[j+1] (u i)) atTop (𝓝 (h^[j+1] x)) := by
      simp only [iterate_succ_apply']
      exact (hh _ hx).eval (u := id) tendsto_id ht
    exact ⟨ht',ha.mem_of_tendsto ht' (p.mono fun _ hi => hi.2 _ hj)⟩

theorem limit_follows {v : ℕ → ℂ} (ha : IsClosed A) (hh : ∀ z ∈ A, Joint G z (h z))
    (p : ∀ᶠ i in atTop, follows (G i) A n (u i) (v i))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    follows h A n x y :=
  ⟨tendsto_nhds_unique ((iterates ha hh p hu n le_rfl).1.congr' (p.mono fun _ hi => hi.1)) hv,
    fun j hj => (iterates ha hh p hu j hj).2⟩

/-- F is already in shifted coordinates. The entry may depend on the incoming
point and the perturbation, and must work for every fixed extra depth. -/
structure System (F Y G : ℕ → ℂ → ℂ) (U h : ℂ → ℂ) (A : Set ℂ)
    (C H K : ℝ) (m : ℕ) : Prop where
  room : 2+K-(m:ℝ) < C
  bound : 0 ≤ K
  closed : IsClosed A
  injective : InjOn h A
  physical : ∀ z ∈ A, Joint G z (h z)
  marks : InjOn U (sectionAt H)
  incoming : ∀ w ∈ sectionAt H, Tendsto (fun i => Y i w) atTop (𝓝 (U w))
  entries : ∀ w ∈ sectionAt H, ∃ t : ℕ → ℂ,
    (∀ᶠ i in atTop, ‖t i - w‖ ≤ limitError K H w) ∧
    ∀ n : ℕ, m ≤ n → ∀ᶠ i in atTop, follows (G i) A n (F i (t i-n)) (Y i w)

theorem System.subseq (d : System F Y G U h A C H K m) (hs : Tendsto σ atTop atTop) :
    System (F ∘ σ) (Y ∘ σ) (G ∘ σ) U h A C H K m := by
  refine ⟨d.room,d.bound,d.closed,d.injective,?_,d.marks,fun w hw => (d.incoming w hw).comp hs,?_⟩
  · intro z hz
    exact JointTransit.joint (f := G ∘ σ) (fun _ hp => (d.physical _ hz).eval hs hp)
  intro w hw
  obtain ⟨t,ht,he⟩ := d.entries w hw
  exact ⟨t ∘ σ,hs.eventually ht,fun n hn => hs.eventually (he n hn)⟩

end LeanLibrary.OutgoingTrace
