module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReturnPath

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

theorem target_nat (u : ℂ) (n : ℕ) : target (u+n) = target u := by
  have ht : turn (-(n:ℂ)) = 1 := turn_one_iff.mpr ⟨-(n:ℤ),by push_cast; rfl⟩
  unfold turn at ht
  rw [target,target,neg_add,turn,turn,mul_add,Complex.exp_add,ht,mul_one]

theorem Branch.after_turns (h : Branch F D k g r) (s : Sheet F D) (d : DisksAt F D 1)
    (hu : u ∈ high r) (hv : Exit F D k v)
    (hl : Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v))
    {b : J → ℂ} (hb : Continuous b) (hn : ∀ t, b t ∉ D) (h0 : b 0 = target u) :
    ∃ f : ℕ → J → ℂ, (∀ n, Continuous (f n)) ∧ (∀ n, f n 0 = g (u+n)) ∧
      (∀ n t, f n t ∈ Fiber F D (b t) (k+1)) ∧ TendstoUniformly f (fun _ => v) atTop ∧
      TendstoUniformly (fun n => mark F k ∘ f n) (fun _ => mark F k v) atTop := by
  have H (n : ℕ) : g (u+n) ∈ Fiber F D (b 0) (k+1) := by
    rw [h0,← target_nat u n]
    exact h.sol _ (by simpa [high] using hu)
  choose f hf he ht using fun n => s.lift_path d hb hn (H n)
  have hc : Tendsto (fun n : ℕ => f n 0) atTop (𝓝 v) := by
    apply (hl.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    exact Eventually.of_forall fun n => by simp [he]
  have hw : TendstoUniformly f (fun _ => v) atTop := by
    refine hv.return_path s d hb (fun t h => hn t (h.symm ▸ s.inside)) hf
      (fun n t => (ht n t).1) ?_ hc
    exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
      Eventually.of_forall fun n t => by simpa [(ht n t).2] using hε
  refine ⟨f,hf,he,ht,hw,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (s.analytic hv.before le_rfl).continuousAt ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hw δ hδ] with n hn t
  rw [dist_comm]
  exact hd ((dist_comm _ _).trans_lt (hn t))

end LeanLibrary.EscapePaths
