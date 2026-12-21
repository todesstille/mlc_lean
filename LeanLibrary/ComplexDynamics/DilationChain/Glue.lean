module

public import LeanLibrary.ComplexDynamics.DilationChain.Layers

/-! DilationChain — Glue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DilationChain

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

open LeanLibrary.ExternalBand

/-- The extension is known as germs under each of the k+1 dilations,
so the statement controls both sides of each seam. -/
def Extends (f ψ g : ℂ → ℂ) (L : ℂ) (S : Set ℂ) (k : ℕ) :=
  ∀ i ≤ k, ∀ z ∈ S, ∀ᶠ w in 𝓝 z, g (L^i*w) = f^[i] (ψ w)

theorem Extends.analytic (he : Extends f ψ g L S n) (hl : L ≠ 0)
    (ha : ∀ i ≤ n, AnalyticOnNhd ℂ (fun z => f^[i] (ψ z)) S) :
    AnalyticOnNhd ℂ g (layers L S n) := by
  rintro _ ⟨i,hi,z,hz,rfl⟩
  have hn := pow_ne_zero i hl
  have hc : Tendsto (fun w : ℂ => w/L^i) (𝓝 (L^i*z)) (𝓝 z) := by
    simpa only [id_eq,mul_div_cancel_left₀ _ hn] using
      (continuous_id.div_const (L^i)).tendsto (L^i*z)
  have hh : AnalyticAt ℂ (fun w => f^[i] (ψ (w/L^i))) (L^i*z) := by
    apply AnalyticAt.comp (g := fun w => f^[i] (ψ w)) (f := fun w => w/L^i)
    · rw [mul_div_cancel_left₀ _ hn]
      exact ha _ hi _ hz
    exact analyticAt_id.div_const
  apply hh.congr
  filter_upwards [hc.eventually (he _ hi _ hz)] with w hw
  simpa only [mul_div_cancel₀ _ hn] using hw.symm

theorem assemble (h : Chart f L S ψ) (hl : L ≠ 0)
    (hs : IsClosed S) (hd : Spaced L S)
    (ha : ∀ i ≤ n, AnalyticOnNhd ℂ (fun z => f^[i] (ψ z)) S) :
    ∃ g, Chart f L (layers L S n) g ∧ Extends f ψ g L S n := by
  induction n with
  | zero =>
    rw [first]
    refine ⟨ψ,h,?_⟩
    intro i hi z _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp
  | succ k ih =>
    obtain ⟨g,hg,hg'⟩ := ih (fun i hi => ha i (by omega))
    obtain ⟨G,hG,hG'⟩ := attach hg hl (closed hs hl k)
    have he : Extends f ψ G L S (k+1) := by
      intro i hi z hz
      have hc (j : ℕ) : Continuous (fun w : ℂ => L^j*w) := by fun_prop
      by_cases hm : i ≤ k
      · have hx : L^i*z ∈ layers L S k := ⟨i,hm,z,hz,rfl⟩
        filter_upwards [((hc i).tendsto z).eventually (hG _ hx),hg' _ hm z hz] with w hw h₁
        exact hw.trans h₁
      obtain rfl : i = k+1 := by omega
      have hx : L^k*z ∈ layers L S k := ⟨k,le_rfl,z,hz,rfl⟩
      filter_upwards [((hc k).tendsto z).eventually (hG' _ hx),hg' k le_rfl z hz] with w hw h₁
      rw [pow_succ',mul_assoc,iterate_succ_apply']
      exact hw.trans (congrArg f h₁)
    refine ⟨G,⟨he.analytic hl ha,?_⟩,he⟩
    intro z hz hw
    have hj := previous hd hl hz hw
    filter_upwards [hG _ hj,hG' _ hj] with w hw₁ hw₂
    exact (congrArg f hw₁).trans hw₂.symm

end LeanLibrary.DilationChain
