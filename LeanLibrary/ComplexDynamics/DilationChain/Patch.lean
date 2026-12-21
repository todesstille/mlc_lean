module

public import LeanLibrary.ComplexDynamics.ExternalBand.Result

/-! Gluing analytic sectors along arbitrarily many dilations. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DilationChain

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

open LeanLibrary.ExternalBand

/-- Glue two functions as germs on closed sets. The result agrees
on actual neighborhoods, even along the common boundary. -/
theorem patch (hs : IsClosed S) (ht : IsClosed T)
    (he : ∀ x ∈ S, x ∈ T → f =ᶠ[𝓝 x] g) :
    ∃ ψ : ℂ → ℂ, (∀ x ∈ S, ψ =ᶠ[𝓝 x] f) ∧ (∀ x ∈ T, ψ =ᶠ[𝓝 x] g) := by
  classical
  let G := {x | ∀ᶠ y in 𝓝 x, f y = g y}
  have hg : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hd : Disjoint (S \ G) T := by
    exact Set.disjoint_left.mpr fun x hx ht' => hx.2 (he x hx.1 ht')
  obtain ⟨A,B,hA,hB,ha,hb,hsep⟩ := normal_separation (hs.sdiff hg) ht hd
  refine ⟨fun z => if z ∈ A then f z else g z,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ G
    · filter_upwards [show ∀ᶠ y in 𝓝 x, f y = g y from h] with z hz
      simp only [hz,ite_self]
    filter_upwards [hA.mem_nhds (ha ⟨hx,h⟩)] with z hz
    exact ite_eq_left hz
  intro x hx
  filter_upwards [hB.mem_nhds (hb hx)] with z hz
  simp [Set.disjoint_left.mp hsep.symm hz]

/-- Adjoin a dilate of the source set and prescribe the transition
as a germ above every old point. -/
theorem attach (h : Chart f L S ψ) (hl : L ≠ 0) (hs : IsClosed S) :
    ∃ χ : ℂ → ℂ, (∀ z ∈ S, χ =ᶠ[𝓝 z] ψ) ∧
      ∀ z ∈ S, ∀ᶠ w in 𝓝 z, χ (L*w) = f (ψ w) := by
  have ht : IsClosed ((fun z => L*z) '' S) :=
    (Homeomorph.mulLeft₀ L hl).isClosedMap _ hs
  have he : ∀ x ∈ S, x ∈ (fun z => L*z) '' S →
      ψ =ᶠ[𝓝 x] (fun y => f (ψ (y/L))) := by
    rintro _ hw ⟨z,hz,rfl⟩
    have hc : Tendsto (fun w : ℂ => w/L) (𝓝 (L*z)) (𝓝 z) := by
      simpa only [id_eq,mul_div_cancel_left₀ _ hl] using
        (continuous_id.div_const L).tendsto (L*z)
    filter_upwards [hc.eventually (h.law z hz hw)] with w he
    simpa only [mul_div_cancel₀ _ hl] using he.symm
  obtain ⟨χ,hχ,hf⟩ := patch hs ht he
  refine ⟨χ,hχ,?_⟩
  intro z hz
  have hc : Continuous (fun w : ℂ => L*w) := by fun_prop
  filter_upwards [(hc.tendsto z).eventually (hf _ ⟨z,hz,rfl⟩)] with w hw
  simpa only [mul_div_cancel_left₀ _ hl] using hw

end LeanLibrary.DilationChain
