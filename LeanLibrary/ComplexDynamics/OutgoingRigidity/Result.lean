module

public import LeanLibrary.ComplexDynamics.OutgoingRigidity.Trace

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutgoingRigidity — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingRigidity

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}

variable {A : Set ℂ} {m : ℕ} {S T : ℂ → ℂ}

def slice (H : ℝ) (b : ℝ) : ℂ := b + ((H+1:ℝ):ℂ)*I

theorem on_slice {b : ℝ} (hb : b ∈ Ioo (1:ℝ) 2) (H : ℝ) : slice H b ∈ sectionAt H := by
  simpa [sectionAt,slice] using hb

theorem slice_bound {b : ℝ} (hb : b ∈ Ioo (1:ℝ) 2) (H : ℝ) :
    ‖slice H b‖ ≤ 2 + |H+1| := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by linarith [hb.1] : 0 < b)]
  linarith [hb.2]

theorem Trace.spread (d : Trace f U h A C H K m S) (hi : InjOn U (sectionAt H))
    {P Q : ℂ → ℂ} {B : ℝ} (hp : AnalyticOnNhd ℂ P (outlet B))
    (hq : AnalyticOnNhd ℂ Q (outlet B))
    (he : ∀ᶠ n : ℕ in atTop, ∀ w ∈ sectionAt H, P (S w-n) = Q (S w-n)) :
    EqOn P Q (outlet B) := by
  let R₀ := K*Real.exp (-2*Real.pi*1)+(2+|H+1|)
  obtain ⟨n,hn,hu,hl⟩ := (he.and ((eventually_ge_atTop m).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (R₀-B))))).exists
  let X : ℝ → ℂ := fun b => S (slice H b) - n
  have hx : InjOn X (Ioo 1 2) := by
    intro x h₁ y h₂ hxy
    have hs := on_slice h₁ H
    have ht := on_slice h₂ H
    have hu' := hi hs ht (by
      rw [← (d.returns _ hs n hu).1,← (d.returns _ ht n hu).1]
      exact congrArg (h^[n] ∘ f) hxy)
    simpa [slice] using congrArg Complex.re hu'
  have hb : X '' Ioo 1 2 ⊆ closedBall (-(n:ℂ)) R₀ := by
    rintro _ ⟨b,hb,rfl⟩
    rw [mem_closedBall,dist_eq_norm]
    have hd := d.decay _ (on_slice hb H)
    have ht : limitError K H (slice H b) = K * Real.exp (-2*Real.pi*1) := by
      simp [limitError,slice]
    rw [ht] at hd
    unfold X
    rw [sub_neg_eq_add,sub_add_cancel]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd (slice_bound hb H))
  obtain ⟨x,hx₀,he'⟩ := (isCompact_closedBall _ _).isCountablyCompact.exists_accPt_of_infinite hb
    ((Ioo_infinite (show (1:ℝ) < 2 by norm_num)).image hx)
  have hc : x ∈ outlet B := by
    have hr := (abs_re_le_norm _).trans (mem_closedBall_iff_norm.mp hx₀)
    rw [sub_re,neg_re,natCast_re] at hr
    exact show x.re < B by linarith [(abs_le.mp hr).2]
  apply hp.eqOn_of_preconnected_of_frequently_eq hq (outlet_connected B) hc
  apply (frequently_mem_iff_neBot.mpr (show (𝓝[≠] x ⊓ 𝓟 (X '' Ioo 1 2)).NeBot from he')).mono
  rintro _ ⟨b,hb,rfl⟩
  exact hn _ (on_slice hb H)

theorem Trace.unique (d : Trace f U h A C H K m S) (e : Trace g U h A C H K m T)
    (hi : InjOn h A) (hu : InjOn U (sectionAt H)) : EqOn f g (outlet C) := by
  apply d.spread hu d.regular e.regular
  filter_upwards [eventually_ge_atTop m] with n hn w hw
  have he := (d.returns w hw n hn).unique (e.returns w hw n hn) hi
  rwa [← d.same_entry e hi hw] at he

end LeanLibrary.OutgoingRigidity
