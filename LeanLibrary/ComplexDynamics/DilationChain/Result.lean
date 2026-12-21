module

public import LeanLibrary.ComplexDynamics.DilationChain.Glue

/-! DilationChain — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DilationChain

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

open LeanLibrary.ExternalBand

/-- For an overlap of the two ends of the long band, its lower point
lies in the very first seam. This uses only spacing and no convexity. -/
theorem ends {z : ℂ} (hd : Spaced L S) (hl : L ≠ 0)
    (hz : z ∈ layers L S n) (hw : L^(n+1)*z ∈ layers L S n) :
    z ∈ S ∧ L*z ∈ S := by
  obtain ⟨i,hi,w,hv,rfl⟩ := hz
  obtain ⟨j,hj,y,hy,he⟩ := hw
  have hx : L^(n+1+i-j)*w = y := by
    apply mul_left_cancel₀ (pow_ne_zero j hl)
    rw [he,← mul_assoc,← pow_add,show j+(n+1+i-j) = n+1+i by omega,← mul_assoc,← pow_add]
  have hu : n+1+i-j < 2 := by
    by_contra! h
    exact hd _ h w hv (by rwa [hx])
  have hj' : n+1+i-j = 1 := by omega
  rw [hj',pow_one] at hx
  obtain rfl : i = 0 := by omega
  rw [pow_zero,one_mul,hx]
  exact ⟨hv,hy⟩

theorem Extends.long (he : Extends f ψ g L S n) (h : Chart f L S ψ)
    (hl : L ≠ 0) (hd : Spaced L S)
    (ha : AnalyticOnNhd ℂ g (layers L S n)) :
    Chart (f^[n+1]) (L^(n+1)) (layers L S n) g := by
  refine ⟨ha,?_⟩
  intro z hz hw
  obtain ⟨h₁,h₂⟩ := ends hd hl hz hw
  have hc : Continuous (fun w : ℂ => L*w) := by fun_prop
  filter_upwards [he 0 (Nat.zero_le n) _ h₁,h.law z h₁ h₂,
    (hc.tendsto z).eventually (he n le_rfl _ h₂)] with w hw₁ hw₂ hw₃
  simp only [pow_zero,one_mul,iterate_zero_apply] at hw₁
  rw [hw₁,pow_succ,mul_assoc,iterate_succ_apply,hw₂]
  exact hw₃.symm

/-- A single analytic function realizes both clocks on a domain
containing the full starting band, for every finite number of steps. -/
theorem both (h : Chart f L S ψ) (hl : L ≠ 0)
    (hs : IsCompact S) (hd : Spaced L S)
    (ha : ∀ i ≤ n, AnalyticOnNhd ℂ (fun z => f^[i] (ψ z)) S) :
    ∃ g, Extends f ψ g L S n ∧ ∃ V, IsOpen V ∧ layers L S n ⊆ V ∧
      Chart f L V g ∧ Chart (f^[n+1]) (L^(n+1)) V g := by
  obtain ⟨g,hg,he⟩ := assemble h hl hs.isClosed hd ha
  have hK := compact hs L n
  obtain ⟨U,hu,h₁,_,h₂⟩ := hg.thicken hK isOpen_univ (subset_univ _)
  obtain ⟨V,hv,h₃,h₄,h₅⟩ := (he.long h hl hd hg.analytic).thicken hK hu h₁
  exact ⟨g,he,V,hv,h₃,h₂.restrict h₄,h₅⟩

end LeanLibrary.DilationChain
