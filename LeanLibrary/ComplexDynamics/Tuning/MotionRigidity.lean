module

public import LeanLibrary.ComplexDynamics.Tuning.PulledMotion
public import LeanLibrary.ComplexDynamics.Tuning.InverseTrace

/-! A normalized quasiconformal conjugacy with given exterior data
is determined by a pullback through the source alone. -/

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

/-- Identification requires only local Sobolev bounds for the candidate.
The principal solution itself has the stronger global integrability. -/
theorem identify (hG : PlaneQC G) (hlim : Tendsto (fun z => G z - z) (cobounded ℂ) (𝓝 0))
    (h : Solution b₀ p H u v) (hp : 2 ≤ p) (hk : k < 1) (d : Data b₀ k R)
    (he : second G / first G =ᵐ[volume] b₀) : G = H := by
  obtain ⟨C,hC,hb⟩ := hG.bound
  have hc : Bound G C := fun _ h => (hb _ h).1
  have hd : Differentiable ℂ (G ∘ H.symm) := by
    intro x
    apply factor h hp hk d G.continuous (measurable_fderiv ℝ _)
    · let V : Opens ℂ := ⟨ball (H.symm x) 1,isOpen_ball⟩
      have hv : IsBounded (V : Set ℂ) := isBounded_ball
      exact ⟨V,mem_ball_self one_pos,hv,hc.weak hv⟩
    filter_upwards [he,classical_bound hc] with z hz h'
    have h₁ := local_dilatation G.continuous (hG.direct _ _ rfl) h'.1 hC h'.2
    have h₂ : b₀ z * first G z = second G z := by
      by_cases hn : first G z = 0
      · simp [hn] at h₁
        simp [hn,h₁]
      rw [← hz,Pi.div_apply,div_mul_cancel₀ _ hn]
    exact ⟨first G z,by rw [h₂]; exact fderiv_eq_wirtingerPartsCLM _ _⟩
  have hs := h.infinity
  rw [cobounded_eq_cocompact] at hlim hs
  have hl : Tendsto (G ∘ H.symm - id) (cocompact ℂ) (𝓝 0) := by
    have ht := (hlim.sub hs).comp (isProperMap_iff_tendsto_cocompact.mp H.symm.isProperMap).2
    simpa [comp_def,Pi.sub_def] using ht
  have hi := (hd.sub differentiable_id).eq_const_of_tendsto_cocompact hl
  exact Homeomorph.ext fun z => by simpa using sub_eq_zero.mp (congrFun hi (H z))

theorem regular_iterate (a : ℂ) (n : ℕ) :
    ∀ᵐ z ∂volume, deriv ((quadraticMap a)^[n]) z ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [quadratic_ae a ih,off_point 0] with z hz hn
    rw [iterate_succ,deriv_comp _ ((differentiable_quadraticMap a).iterate n _)
      (differentiable_quadraticMap a _),(hasDerivAt_quadraticMap _ _).deriv]
    exact mul_ne_zero hz (by simp [hn])

theorem as_real (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt f (wirtingerPartsCLM (deriv f z) 0) z := by
  convert hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
  ext1 w
  simp [wirtingerPartsCLM_apply,mul_comm]

theorem ratio_pullback (hG : PlaneQC G) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : Nonsingular f) (h₁ : ∀ᵐ z ∂volume, deriv f z ≠ 0)
    (h₂ : ∀ᵐ z ∂volume, deriv g z ≠ 0)
    (he : ∀ z ∈ A, G ∘ f =ᶠ[𝓝 z] g ∘ G) :
    ∀ᵐ z ∂volume, z ∈ A → (second G / first G) z =
      (second G / first G) (f z) * conj (deriv f z) / deriv f z := by
  obtain ⟨C,_,hb⟩ := hG.bound
  have hc : Bound G C := fun _ h => (hb _ h).1
  have hd := classical_bound hc
  filter_upwards [hd,hn hd,h₁,(nonsingular hG).ae h₂] with z hz hz' hf' hg' ha
  have h := hz.1
  have h' := hz'.1
  rw [fderiv_eq_wirtingerPartsCLM] at h h'
  have eq := (h'.comp z (as_real (hf z))).unique
    (((as_real (hg _)).comp z h).congr_of_eventuallyEq (he z ha))
  exact (eq_div_iff hf').mpr (ratio_chain hf' hg' eq).symm

theorem matched_ratio (hG : PlaneQC G) (hA : IsClosed A) (hs : IsCompact (staysIn f A))
    (ht : TraceOn (staysIn f A) G) (ho : EqOn G l Aᶜ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : Nonsingular f) (h₁ : ∀ᵐ z ∂volume, deriv f z ≠ 0)
    (h₂ : ∀ᵐ z ∂volume, deriv g z ≠ 0)
    (he : ∀ z ∈ A, G ∘ f =ᶠ[𝓝 z] g ∘ G) :
    second G / first G =ᵐ[volume] spread f A (second l / first l) := by
  refine spread_unique hn (.of_forall fun z hz => ?_) ?_
    (ratio_pullback hG hf hg hn h₁ h₂ he)
  · have eq : ⇑G =ᶠ[𝓝 z] l := eventually_of_mem (hA.isOpen_compl.mem_nhds hz) ho
    simp only [Pi.div_apply,first,second,wirtingerDeriv_apply,conjWirtingerDeriv_apply,
      eq.fderiv_eq (𝕜:=ℝ)]
  filter_upwards [trace_differential hs hG ht] with z h' hz
  have ha := (h' hz).2 I
  simp [Pi.div_apply,second,conjWirtingerDeriv_apply,ha,← mul_assoc]

/-- Comparison maps need only exist on the prescribed parameter subset.
The resulting motion is defined on the whole parameter domain. -/
theorem exterior_motion {L : ℂ → ℂ → ℂ} {n : ℕ}
    (hA : IsClosed A) (ha : A ⊆ closedBall (0:ℂ) R)
    (hs : IsCompact (staysIn ((quadraticMap a)^[n]) A))
    (h : Coefficients U (fun t => second (L t) / first (L t)) k R)
    (hm : ∀ t ∈ U, Measurable (second (L t) / first (L t))) :
    ∃ Q : ℂ → ℂ ≃ₜ ℂ, (∀ z, DifferentiableOn ℂ (fun t => Q t z) U) ∧
      ∀ t ∈ U, PlaneQC (Q t) ∧ TraceOn (staysIn ((quadraticMap a)^[n]) A) (Q t) ∧
        ∀ G : ℂ ≃ₜ ℂ, PlaneQC G → Tendsto (fun z => G z - z) (cobounded ℂ) (𝓝 0) →
          TraceOn (staysIn ((quadraticMap a)^[n]) A) G → EqOn G (L t) Aᶜ →
          (∀ z ∈ A, G ∘ (quadraticMap a)^[n] =ᶠ[𝓝 z] (quadraticMap t)^[n] ∘ G) →
          G = Q t := by
  classical
  have hf := (differentiable_quadraticMap a).iterate n
  have h' := h.pull hf hA.measurableSet ha hm
  let μ := fun t => spread ((quadraticMap a)^[n]) A (second (L t) / first (L t))
  obtain ⟨p,_,_,hp,_,_,_,_,H⟩ := measurable_riemann_mapping h.small
  have ex (t : ℂ) : ∃ Q : ℂ ≃ₜ ℂ, ∀ _ : t ∈ U, ∃ u v, Solution (μ t) p Q u v := by
    by_cases ht : t ∈ U
    · obtain ⟨Q,u,v,hq,_⟩ := H (h'.data t ht)
      exact ⟨Q,fun _ => ⟨u,v,hq⟩⟩
    exact ⟨Homeomorph.refl _,fun hh => (ht hh).elim⟩
  choose Q hQ using ex
  refine ⟨Q,h'.motion (A:=fun t => Q t) (fun t ht => ?_),fun t ht => ?_⟩
  · obtain ⟨u,v,hq⟩ := hQ t ht
    exact ⟨p,u,v,hp.le,hq⟩
  obtain ⟨u,v,hq⟩ := hQ t ht
  refine ⟨plane_of_solution hq (h'.data t ht) h.small hp.le,
    hq.traceOn hp.le hs.isBounded ?_,fun G hg hl ht' ho he => ?_⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    obtain ⟨j,hj⟩ := (spread_eventually (f:=(quadraticMap a)^[n]) (A:=A)
      (b₀:=second (L t) / first (L t)) z).exists
    exact hj.symm.trans (propagate_stays hz j)
  exact identify hg hl hq hp.le h.small (h'.data t ht)
    (matched_ratio hg hA hs ht' ho hf ((differentiable_quadraticMap t).iterate n)
      (nonsingular_quadratic a n) (regular_iterate a n) (regular_iterate t n) he)

end Variation

end LeanLibrary.Tuning
