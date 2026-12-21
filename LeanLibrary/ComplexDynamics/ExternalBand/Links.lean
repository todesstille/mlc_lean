module

public import LeanLibrary.ComplexDynamics.ExternalBand.Open

/-! ExternalBand — Links. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalBand

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

variable {m : ℕ} {b M : ℂ} {χ : ℂ → ℂ}

/-- A transition from one parameterization to another, with arbitrary
translation of the external argument. Zero time allows changes of sheet. -/
def Link (f ψ χ : ℂ → ℂ) (S : Set ℂ) (n : ℕ) (L a : ℂ) :=
  ∀ z ∈ S, ∀ᶠ w in 𝓝 z, f^[n] (ψ w) = χ (L*w + a)

theorem Chart.link (h : Chart f L S ψ) (ht : T ⊆ S)
    (hs : MapsTo (fun z => L*z) T S) : Link f ψ ψ T 1 L 0 := by
  intro z hz
  simpa only [iterate_one,add_zero] using h.law z (ht hz) (hs hz)

theorem Link.trans (h : Link f ψ χ S n L a) (g' : Link f χ τ T m M b)
    (hT : MapsTo (fun z => L*z+a) S T) :
    Link f ψ τ S (m+n) (M*L) (M*a+b) := by
  intro z hz
  have hc : Continuous (fun w : ℂ => L*w+a) := by fun_prop
  filter_upwards [h z hz,(hc.tendsto z).eventually (g' _ (hT hz))] with w hw hw'
  rw [iterate_add_apply,hw,show M*L*w+(M*a+b) = M*(L*w+a)+b by ring]
  exact hw'

/-- Project any affine return around its fixed point in the external
plane. This only uses a semiconjugacy near the incoming end. -/
theorem Link.project (h : Link f ψ ψ S n L a)
    (ha : L*b+a = b)
    (hS : ∀ z ∈ T, L*z ∈ T → b+z ∈ S)
    (hψ : ∀ z ∈ T, AnalyticAt ℂ ψ (b+z))
    (hπ : ∀ z ∈ T, AnalyticAt ℂ π₀ (ψ (b+z)))
    (hg : ∀ z ∈ T, L*z ∈ T → ∀ᶠ y in 𝓝 (ψ (b+z)), g (π₀ y) = π₀ (f^[n] y)) :
    Chart g L T (fun z => π₀ (ψ (b+z))) := by
  have hc : Continuous (fun z : ℂ => b+z) := by fun_prop
  refine ⟨fun z hz => (hπ z hz).comp (f := fun w => ψ (b+w)) ((hψ _ hz).comp (analyticAt_const.fun_add analyticAt_id)),?_⟩
  intro z hz hy
  have hh : Tendsto (fun w : ℂ => ψ (b+w)) (𝓝 z) (𝓝 (ψ (b+z))) :=
    (hψ z hz).continuousAt.tendsto.comp (hc.tendsto z)
  filter_upwards [(hc.tendsto z).eventually (h _ (hS _ hz hy)),
    hh.eventually (hg _ hz hy)] with w hw hw'
  have heq : L*(b+w)+a = b+L*w := by rw [mul_add,add_right_comm,ha]
  exact hw'.trans (congrArg π₀ (hw.trans (congrArg ψ heq)))

theorem Link.center (h : Link f ψ ψ S n L a) (hl : L ≠ 1)
    (hS : ∀ z ∈ T, L*z ∈ T → a/(1-L)+z ∈ S)
    (hψ : ∀ z ∈ T, AnalyticAt ℂ ψ (a/(1-L)+z)) :
    Chart (f^[n]) L T (fun z => ψ (a/(1-L)+z)) := by
  have he : L*(a/(1-L))+a = a/(1-L) := by
    have hu : 1-L ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
    field_simp
    ring
  exact h.project (π₀ := id) he hS hψ (fun _ _ => analyticAt_id)
    (fun _ _ _ => Eventually.of_forall fun _ => rfl)

/-- Pulling a coordinate back through a locally unique inverse branch
preserves the clock. Only the return of the first end has to stay
inside the uniqueness domain at the other end. -/
theorem Chart.pull (h : Chart f L S ψ) (hχ : AnalyticOnNhd ℂ χ S)
    (hF : ∀ z ∈ S, ∀ᶠ w in 𝓝 z, π₀ (χ w) = ψ w)
    (hc : ∀ z ∈ S, L*z ∈ S → ∀ᶠ y in 𝓝 (χ z), π₀ (g y) = f (π₀ y))
    (hu : ∀ z ∈ S, L*z ∈ S → ∃ A, InjOn π₀ A ∧
      ∀ᶠ w in 𝓝 z, g (χ w) ∈ A ∧ χ (L*w) ∈ A) :
    Chart g L S χ := by
  refine ⟨hχ,?_⟩
  intro z hz hw
  obtain ⟨A,hA,hU⟩ := hu z hz hw
  have hm : Continuous (fun w : ℂ => L*w) := by fun_prop
  filter_upwards [hU,h.law z hz hw,hF z hz,(hm.tendsto z).eventually (hF _ hw),
    (hχ _ hz).continuousAt.tendsto.eventually (hc _ hz hw)] with w h₁ h₂ h₃ h₄ h₅
  exact hA h₁.1 h₁.2 (h₅.trans ((congrArg f h₃).trans (h₂.trans h₄.symm)))

end LeanLibrary.ExternalBand
