module

public import LeanLibrary.ComplexDynamics.Surgery.Infinity

/-! Integration of a global surgery. The analytic input is local, away from a finite branch set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial Asymptotics
variable {d : ℕ} {L : ℂ}

theorem removable {x : ℂ} (hc : Continuous f)
    (hd : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ f z) : DifferentiableAt ℂ f x := by
  obtain ⟨V,hV,hv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
  have ha : DifferentiableOn ℂ f (V \ {x}) := fun _ hz =>
    (show DifferentiableAt ℂ f _ from hv hz).differentiableWithinAt
  exact ((differentiableOn_compl_singleton_and_continuousAt_iff hV).mp
    ⟨ha,hc.continuousAt⟩).differentiableAt hV

/-- Local quasiconformal charts off isolated branch points. We keep the
measurable representative explicit because the orbit condition is pointwise. -/
structure Piecewise (g a b : ℂ → ℂ) (k : ℝ≥0) : Prop where
  continuous : Continuous g
  first : Measurable a
  second : Measurable b
  bound : ∀ z, ‖b z‖ ≤ (k:ℝ) * ‖a z‖
  regular : ∀ x, (∀ᶠ z in 𝓝 x, g z = g x) ∨
    ∀ᶠ z in 𝓝[≠] x, RegularAt g (fun w => wirtingerPartsCLM (a w) (b w)) z

theorem Piecewise.of_finite (hc : Continuous g) (ha : Measurable a) (hb : Measurable b)
    (hle : ∀ z, ‖b z‖ ≤ (k:ℝ) * ‖a z‖) {S : Set ℂ} (hs : S.Finite)
    (hr : ∀ z ∉ S, RegularAt g (fun w => wirtingerPartsCLM (a w) (b w)) z) :
    Piecewise g a b k := by
  refine ⟨hc,ha,hb,hle,fun x => Or.inr ?_⟩
  have ho : IsOpen (S \ {x})ᶜ := hs.sdiff.isClosed.isOpen_compl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (x:=x) (by simp)),
    self_mem_nhdsWithin] with z hz hn
  exact hr z fun h => hz ⟨h,hn⟩

structure Integrated (g a b : ℂ → ℂ) (d : ℕ) (L : ℂ) (k : ℝ≥0)
    (H : ℂ ≃ₜ ℂ) (P : ℂ[X]) : Prop where
  degree : P.natDegree = d
  leading : P.leadingCoeff = L
  intertwines : Semiconj H g (fun z => P.eval z)
  structureData : ∃ (R : ℝ) (μ : ℂ → ℂ) (p : ℝ≥0∞) (u v : ℂ → ℂ),
    Measurable μ ∧ Data μ k R ∧ Invariant g a b μ ∧
    (∀ z, (∀ n : ℕ, b (g^[n] z) = 0) → μ z = 0) ∧
    2 < p ∧ p ≠ ∞ ∧ Solution μ p H u v

/-- The nonconformal locus and all its backward iterates are confined
to one bounded region. Only the leading asymptotic is needed at infinity. -/
theorem integrate (h : Piecewise g a b k) (hk : k < 1)
    (hs : SinglePass g b) (ho : ∀ z ∉ closedBall (0:ℂ) R, ∀ n : ℕ, b (g^[n] z) = 0)
    (hlead : Leading g d L) (hd : 0 < d) (hL : L ≠ 0) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : ℂ[X]), Integrated g a b d L k H P := by
  obtain ⟨μ,hm,hb,hi,hz⟩ := hs.integrate h.continuous.measurable h.first h.second h.bound
  have hd' : Data μ k R := ⟨hm.aestronglyMeasurable,.of_forall hb,
    .of_forall fun z hn => hz z (ho z hn)⟩
  obtain ⟨p,_,_,hp,ht,_,_,_,hr⟩ := measurable_riemann_mapping hk
  obtain ⟨H,u,v,hH,_⟩ := hr hd'
  have hh : Differentiable ℂ (H ∘ g ∘ H.symm) := by
    intro x
    rcases h.regular (H.symm x) with he|he
    · refine (differentiableAt_const (H (g (H.symm x)))).congr_of_eventuallyEq ?_
      filter_upwards [(H.symm.continuous.tendsto x).eventually he] with z hz
      exact congrArg H hz
    · apply removable (H.continuous.comp (h.continuous.comp H.symm.continuous))
      rw [← H.symm.map_punctured_nhds_eq] at he
      exact (eventually_map.mp he).mono fun _ hz =>
        hi.conjugate_at h.continuous h.first h.second hm hH hp.le hk hd' hz
  obtain ⟨P,hP,hc,hg⟩ := (hlead.conjugate hd hH.infinity).polynomial hh hd hL
  refine ⟨H,P,hP,hc,?_,R,μ,p,u,v,hm,hd',hi,hz,hp,ht,hH⟩
  exact fun z => by simpa using congrFun hg (H z)

end LeanLibrary.Surgery
