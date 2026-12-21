module

public import LeanLibrary.ComplexDynamics.CollarExtension.Isotopy

/-! Quasiconformal extension for the normalizations of the two analytic returns. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CollarExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

open LeanLibrary.PlaneExtension LeanLibrary.AnalyticMotion
open LeanLibrary.InouShishikuraDomain LeanLibrary.ModelCollar LeanLibrary.ParabolicReturn
variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {t u r R : ℝ}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

open LeanLibrary.InouShishikura LeanLibrary.SignedOrbit

theorem on_subcollar (d : ParabolicReturn.Normalized f) (hr : 0 < r) (hr' : r < 0.999) :
    ∃ H, Ambient H ∧ EqOn H f (L '' closedBall 0 r) := by
  have hsub : ball (0:ℂ) 0.999 ⊆ ball (0:ℂ) 1 := ball_subset_ball (by norm_num)
  have hl := chart_analytic.mono hsub
  have hi := chart_inj.mono hsub
  have hm : MapsTo L (ball 0 0.999) collar := fun _ hz => mem_image_of_mem L hz
  have h₀ : L 0 = 0 := by simp [L]
  have hg : AnalyticOnNhd ℂ (f ∘ L) (ball 0 0.999) :=
    fun z hz => (d.analytic _ (hm hz)).comp (hl _ hz)
  have hd : deriv L 0 = deriv (f ∘ L) 0 := by
    have hc := d.analytic (L 0) (hm (mem_ball_self (by norm_num)))
    rw [deriv_comp _ hc.differentiableAt (hl _ (mem_ball_self (by norm_num))).differentiableAt,
      h₀,d.deriv_zero,one_mul]
  obtain ⟨H,hH,he⟩ := shared_derivative hl hi hg (d.injective.comp hi hm)
    hr hr' h₀ (by rw [comp_apply,h₀,d.map_zero]) hd
  refine ⟨H,hH,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact he _ hz

/-- Agreement on the whole closure of V, and identity near infinity. -/
theorem extend (d : ParabolicReturn.Normalized f) :
    ∃ H : ℂ ≃ₜ ℂ, PlaneQC H ∧ Ambient H ∧ EqOn H f (closure domainV) := by
  obtain ⟨H,hH,he⟩ := on_subcollar d (by norm_num : (0:ℝ) < 0.9981) (by norm_num)
  exact ⟨H,hH.qc,hH,he.mono collar_margin⟩

open LeanLibrary.CriticalInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.LogarithmicRotation LeanLibrary.PetalExtension
open LeanLibrary.LocatedReturn LeanLibrary.SheetVertex

theorem extension_represents {φ : ℂ → ℂ} (d : Extended h φ)
    (he : EqOn H φ (closure domainV)) : Represents h H := by
  have hh : EqOn H φ domainV := he.mono subset_closure
  have h₀ : (0 : ℂ) ∈ domainV := mem_insert _ _
  have hev : ⇑H =ᶠ[𝓝 0] φ := (domain_open.eventually_mem h₀).mono fun _ hz => hh hz
  refine ⟨⟨d.normal.differentiableOn.congr hh,H.injective.injOn,
    (hh h₀).trans d.normal.map_zero,hev.deriv_eq.trans d.normal.deriv_zero⟩,?_⟩
  intro z hz
  rw [comp_apply,hh hz,d.equation z (ParabolicReturn.domain_sub hz)]

def QuasiconformalReturn (h : ℂ → ℂ) (S : Set ℂ) (a b : ℂ) (A : ℝ) (l : ℕ) :=
  ∃ (g φ π₀ : ℂ → ℂ) (H : ℂ ≃ₜ ℂ), Extended g φ ∧ PlaneQC H ∧ Ambient H ∧
    EqOn H φ (closure domainV) ∧ Represents g H ∧
    Lifts (twist h (turn a)) (source S a) (twist g (turn b)) (source (H '' domainV) b) π₀ A l

theorem upgrade {a b : ℂ} {A : ℝ} {l : ℕ} (h₀ : Realization h S a b A l) :
    QuasiconformalReturn h S a b A l := by
  obtain ⟨g,φ,Z,hg,hz⟩ := h₀
  obtain ⟨H,hH,ha,he⟩ := extend hg.normal
  refine ⟨g,φ,Z,H,hg,hH,ha,he,extension_represents hg he,?_⟩
  rw [Set.image_congr (he.mono subset_closure)]
  exact hz

theorem both_sectors :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∀ h S, Based h S →
      ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ |a.re| → M ≤ |a⁻¹.re|-C ∧
        ∀ s, Sign s → QuasiconformalReturn h S a (-(angle h a s)) (|a⁻¹.re|-C) l := by
  obtain ⟨C,hC,h⟩ := signed_returns
  exact ⟨C,hC,h.mono fun _ hl M => by
    obtain ⟨δ,hδ,hd⟩ := hl M
    refine ⟨δ,hδ,fun f S hf a ha hn hs => ?_⟩
    obtain ⟨hw,hf⟩ := hd f S hf a ha hn hs
    exact ⟨hw,fun s hsign => upgrade (hf s hsign)⟩⟩

end LeanLibrary.CollarExtension
