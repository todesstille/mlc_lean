module

public import LeanLibrary.ComplexDynamics.Tuning.PulledMotion
public import LeanLibrary.ComplexDynamics.Tuning.ExteriorAgreement

/-! Normalized matching of two extensions with different complex structures
on the intervening annulus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

/-- The affine constant is free. The slope is fixed by the common
leading coefficient of the two extensions. -/
structure GlobalChart (f g : ℂ → ℂ) (K : Set ℂ) (d x : ℂ) (G : ℂ ≃ₜ ℂ) : Prop where
  chart : Realizes f K d G
  globalEq : Semiconj G g (quadraticMap d)
  slope : ∃ b, Tendsto (fun z => G z - x*z) (cobounded ℂ) (𝓝 b)

theorem Extension.chart (e : Extension f g A B U x) (hH : Realizes f K d H)
    (hd : d ∈ mandelbrotSet) (hi : K ⊆ U) (hf : Differentiable ℂ f) :
    K = staysIn f U ∧ ∃ G, GlobalChart f g K d x G := by
  have he : Escape f g U Bᶜ :=
    ⟨e.domain,e.outer.isBounded.subset e.contained,e.agrees,by simpa using e.outer.isBounded,
      e.exit.mono_left (compl_subset_compl.mpr e.encloses),
      e.exit.mono_left (compl_subset_compl.mpr (e.encloses.trans e.contained)),e.escape⟩
  have hU (z) (hz : z ∈ U) : DifferentiableAt ℂ g z :=
    (hf z).congr_of_eventuallyEq (e.agrees.symm.eventuallyEq_of_mem (e.domain.mem_nhds hz))
  have ho (z) (hz : z ∉ B \ U) : DifferentiableAt ℂ g z := by
    by_cases h : z ∈ U
    · exact hU z h
    exact e.analytic z fun h' => hz ⟨h',h⟩
  obtain ⟨k,hk,hp⟩ := smooth_piecewise e.smooth (e.outer.diff e.domain)
    (fun z h => e.positive z fun h' => h.2 (e.encloses h')) ho
  obtain ⟨R,hr⟩ := e.outer.isBounded.subset_closedBall 0
  obtain ⟨heq,G,L,b,hg,hm,hl,_,_,_,_,_,_,hs⟩ := normalized_of_escape hH hd hi he hp hk
    (fun z hz => second_zero (hU z hz)) (fun z hz => second_zero (e.analytic z hz))
    (by simpa using hr) e.leading e.nonzero
  refine ⟨heq,G,hg,hm,b,?_⟩
  have ht := (hs.infinity.const_mul x).add_const b
  rw [mul_zero,zero_add] at ht
  exact ht.congr' (.of_forall fun z => by dsimp only; rw [hl]; ring)

theorem same_complement (h : EqOn G L Aᶜ) : G '' A = L '' A := by
  apply compl_injective
  rw [← G.image_compl,← L.image_compl]
  exact h.image_eq

theorem GlobalChart.matching (h₀ : GlobalChart f g K d x G) (h₁ : GlobalChart F P J d x H)
    (hd : d ∈ mandelbrotSet) (hi : K ⊆ A) (he : IsPreconnected Aᶜ)
    (e : Extension f g A B U x) (e' : Extension F P (L '' A) B V x)
    (hl : EqOn L id Bᶜ) (hp : ∀ z ∈ Aᶜ, P (L z) = g z) :
    let Q := G.trans H.symm
    PlaneQC Q ∧ Tendsto (fun z => Q z - z) (cobounded ℂ) (𝓝 0) ∧
    TraceOn K Q ∧ EqOn Q L Aᶜ ∧
    (∀ z ∈ A, Q ∘ f =ᶠ[𝓝 z] F ∘ Q) ∧ EqOn (H ∘ Q) G univ := by
  let Q := G.trans H.symm
  have ha := e.encloses.trans e.contained
  have ho : Bᶜ ⊆ Aᶜ := compl_subset_compl.mpr ha
  have hm := e.exit.mono_right ho
  have hv : ∀ z ∈ Aᶜ, Tendsto (fun n : ℕ => g^[n] z) atTop (cobounded ℂ) := by
    intro z hz
    exact (tendsto_add_atTop_iff_nat 1).mp (e.escape _ (e.exit hz))
  have hc : ∀ z ∈ Aᶜ, G z ≠ 0 := by
    intro z hz heq
    have hh := critical_filled hd
    rw [← h₀.chart.topological.filled_image,← heq,G.injective.mem_set_image] at hh
    exact hz (hi hh)
  obtain ⟨b,hb⟩ := h₀.slope
  obtain ⟨a,ha'⟩ := h₁.slope
  have hG := exterior_agreement (G:=G) (H:=L.trans H) (b:=b-a) he e.smooth.continuous hm hv
    (fun z _ => h₀.globalEq z) (fun z hz => by
      change H (L (g z)) = quadraticMap d (H (L z))
      rw [hl (e.exit hz),← h₁.globalEq,hp _ hz]; rfl) hc (by
        refine (hb.sub ha').congr' ?_
        filter_upwards [isBounded_def.mp e.outer.isBounded] with z hz
        simp [hl hz])
  have ho' : EqOn Q L Aᶜ := fun z hz => by
    change H.symm (G z) = _
    rw [hG hz,Homeomorph.trans_apply,H.symm_apply_apply]
  have hQ : PlaneQC Q := transition_plane (inverse_plane h₀.chart.plane) (inverse_plane h₁.chart.plane)
  have ht : TraceOn K Q :=
    transition_trace (f:=G) (g:=H.symm) (inverse_trace h₀.chart.plane h₀.chart.compact
      h₀.chart.topological.filled_image h₀.chart.hybrid.trace)
      (inverse_trace h₁.chart.plane h₁.chart.compact h₁.chart.topological.filled_image
        h₁.chart.hybrid.trace)
      (h₀.chart.plane.local_bounds h₀.chart.compact.isBounded).1
      (filled_compact _) h₀.chart.compact
      (h₀.chart.topological.filled_image ▸ mapsTo_image G K)
      isOpen_univ (subset_univ _) (fun z _ => G.symm_apply_apply _)
  have hq (z : ℂ) : H (Q z) = G z := H.apply_symm_apply _
  refine ⟨hQ,?_,ht,ho',?_,fun z _ => hq z⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [isBounded_def.mp e.outer.isBounded] with z hz
    rw [ho' (ho hz),hl hz,id_eq,sub_self]
  intro z hz
  have hQz : Q z ∈ V := e'.encloses (by rw [← same_complement ho']; exact mem_image_of_mem Q hz)
  filter_upwards [e.domain.eventually_mem (e.encloses hz),
    Q.continuous.continuousAt.eventually (e'.domain.eventually_mem hQz)] with y hy hy'
  apply H.injective
  simp only [comp_apply]
  change H (Q (f y)) = H (F (Q y))
  rw [e.agrees hy,e'.agrees hy',hq,h₀.globalEq,h₁.globalEq,hq]

end Variation

end LeanLibrary.Tuning
