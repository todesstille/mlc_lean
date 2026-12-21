module

public import LeanLibrary.ComplexDynamics.DbarTransport.Distribution

/-! DbarTransport — Push. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

theorem weight_test (φ : TestFunction Ω ℝ ⊤) (hg : AnalyticOnNhd ℂ g Ω) :
    ∃ ψ : TestFunction Ω ℂ ⊤, ∀ z, ψ z = (φ z : ℂ) * g z := by
  let a := TestFunction.postcompCLM ofRealCLM φ
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => a z * g z) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ (Ω : Set ℂ)
    · exact a.contDiff.contDiffAt.mul ((hg z hz).contDiffAt.restrict_scalars ℝ)
    apply (contDiff_const (c := (0:ℂ))).contDiffAt.congr_of_eventuallyEq
    have he : z ∈ (tsupport a)ᶜ := fun h => hz (a.tsupport_subset h)
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds he] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
  refine ⟨⟨_,hc,a.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans a.tsupport_subset⟩,?_⟩
  intro z
  change a z * g z = _
  simp [a,TestFunction.postcompCLM_apply]

theorem push_test (h : ConformalOn f Ω Δ) (φ : TestFunction Ω ℝ ⊤) :
    ∃ ψ : TestFunction Δ ℂ ⊤, ∀ z ∈ (Ω : Set ℂ), ψ (f z) * deriv f z = φ z := by
  let g := invFunOn f (Ω : Set ℂ)
  have hg : ConformalOn g Δ Ω := LeanLibrary.ConformalEnergy.inverse h
  obtain ⟨ψ,hψ⟩ := weight_test (LeanLibrary.ConformalEnergy.pull hg φ) hg.analytic.deriv
  refine ⟨ψ,fun z hz => ?_⟩
  have hl : LeftInvOn g f Ω := h.bijective.invOn_invFunOn.1
  have he : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [h.source.mem_nhds hz] with w hw using hl hw
  have hd := ((hg.analytic _ (h.bijective.mapsTo hz)).differentiableAt.hasDerivAt.comp z
    (h.analytic z hz).differentiableAt.hasDerivAt).deriv
  rw [he.deriv_eq,deriv_id] at hd
  rw [hψ,LeanLibrary.ConformalEnergy.pull_apply hg φ (h.bijective.mapsTo hz),
    hl hz,mul_assoc,← hd,mul_one]

theorem push_density (h : ConformalOn f Ω Δ) (φ : TestFunction Ω ℝ ⊤)
    (ψ : TestFunction Δ ℂ ⊤) (he : ∀ z ∈ (Ω : Set ℂ), ψ (f z) * deriv f z = φ z)
    {z : ℂ} (hz : z ∈ (Ω : Set ℂ)) :
    2 * (|(fderiv ℝ f z).det| • conjWirtingerDeriv ψ (f z) 1) = gradient φ z := by
  have ha : (fun y => ψ (f y) * deriv f y) =ᶠ[𝓝 z] (fun y => (φ y : ℂ)) := by
    filter_upwards [h.source.mem_nhds hz] with y hy using he y hy
  rw [← jacobian (h.analytic z hz) (ψ.contDiff.differentiable (by simp) _),
    ha.conjWirtingerDeriv_eq,real_gradient]

end LeanLibrary.DbarTransport
