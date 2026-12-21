module

public import LeanLibrary.ComplexDynamics.Tuning.EscapeRigidity

/-! The normalized parameter of an escaping extension is intrinsic even
when its filled set is disconnected. In this case it is the entire
extension, including its exterior, that is held fixed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b z : ℂ} {R C : ℝ} {U : Set ℂ} {p : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet
variable {f e : ℂ → ℂ} {A : Set ℂ}
variable {G H : ℂ ≃ₜ ℂ} {g u v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {K V : Set ℂ} {x d : ℂ}
variable {B : Set ℂ} {F P : ℂ → ℂ} {L : ℂ ≃ₜ ℂ}
variable {c : ℂ}
variable {φ : ℂ → ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {w : ℂ}

open LeanLibrary.RepellingDisk LeanLibrary.ClosedReturnMap LeanLibrary.ReturnMembership
open LeanLibrary.BoundaryExtension LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.WindowTransport LeanLibrary.QuadraticContact

open LeanLibrary.ParameterHeight LeanLibrary.CriticalCoordinate LeanLibrary.ParameterContinuity
open LeanLibrary.HighPotential LeanLibrary.HighUniformization LeanLibrary.MandelbrotUniformization
open LeanLibrary.HighRayError LeanLibrary.ParameterRays LeanLibrary.HighSeriesLimit
open LeanLibrary.HighContraction LeanLibrary.HighStability LeanLibrary.HighInjectivity
open LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.NoIsolatedTips
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ExternalApproximants

theorem GlobalChart.escape_unique (h : GlobalChart f g K c x G)
    (hc : c ∉ mandelbrotSet) (he' : Semiconj H g (quadraticMap d))
    (hb : Tendsto (fun z => H z - x*z) (cobounded ℂ) (𝓝 b)) : c = d := by
  obtain ⟨a,ha⟩ := h.slope
  obtain ⟨C,_,hC⟩ := difference_bound (G:=H) (H:=G) (b:=b-a)
    (by simpa only [sub_sub_sub_cancel_right] using hb.sub ha)
  have he : Semiconj (G.symm.trans H) (quadraticMap c) (quadraticMap d) := by
    intro z
    have hh := h.globalEq (G.symm z)
    rw [G.apply_symm_apply] at hh
    simp only [Homeomorph.trans_apply,← hh,G.symm_apply_apply]
    exact he' _
  exact escape_rigidity he (fun z => by simpa using hC (G.symm z)) hc

/-- The extension is fixed here, including its values outside the
region of polynomial-like dynamics. -/
theorem GlobalChart.unique (h : GlobalChart f g K c x G) (h' : GlobalChart f g K d x H) :
    c = d := by
  by_cases hc : c ∈ mandelbrotSet
  · exact (h.chart.unique ((connected_iff h.chart.hybrid).mpr hc) h'.chart).1
  obtain ⟨b,hb⟩ := h'.slope
  exact h.escape_unique hc h'.globalEq hb

theorem Extension.pieces (e : Extension f g A B U x) (hf : Differentiable ℂ f) :
    ∃ k < (1:ℝ≥0), Piecewise g (first g) (second g) k := by
  apply smooth_piecewise e.smooth (e.outer.diff e.domain)
    (fun z h => e.positive z fun h' => h.2 (e.encloses h'))
  intro z hz
  by_cases h : z ∈ U
  · exact (hf z).congr_of_eventuallyEq (e.agrees.symm.eventuallyEq_of_mem (e.domain.mem_nhds h))
  exact e.analytic z fun h' => hz ⟨h',h⟩

/-- All principal solutions have the same slope after monic centering. -/
def PrincipalChart (f g : ℂ → ℂ) (K : Set ℂ) (d x : ℂ) (k : ℝ≥0) (R : ℝ) (H : ℂ ≃ₜ ℂ) :=
  GlobalChart f g K d x H ∧ ∃ (L : ℂ ≃ₜ ℂ) (b : ℂ), (∀ z, H z = x * L z + b) ∧
    ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p L u v

theorem Extension.unrestricted_controlled (e : Extension f g A B U x) (hf : Differentiable ℂ f)
    (hp : Piecewise g (first g) (second g) k) (hk : k < 1) (hr : B ⊆ closedBall 0 R) :
    ∃ d H, GlobalChart f g (staysIn f A) d x H ∧
      ∃ (L : ℂ ≃ₜ ℂ) (b : ℂ), (∀ z, H z = x * L z + b) ∧
        ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p L u v ∧
          Invariant g (first g) (second g) μ ∧
          ∀ z, (∀ n : ℕ, second g (g^[n] z) = 0) → μ z = 0 := by
  have he : Escape f g U Bᶜ :=
    ⟨e.domain,e.outer.isBounded.subset e.contained,e.agrees,by simpa using e.outer.isBounded,
      e.exit.mono_left (compl_subset_compl.mpr e.encloses),
      e.exit.mono_left (compl_subset_compl.mpr (e.encloses.trans e.contained)),e.escape⟩
  have hU (z) (hz : z ∈ U) : DifferentiableAt ℂ g z :=
    (hf z).congr_of_eventuallyEq (e.agrees.symm.eventuallyEq_of_mem (e.domain.mem_nhds hz))
  obtain ⟨d,H,L,b,hH,hm,hl,μ,p,u,v,hμ,ht,hs,hinv,hz⟩ := unrestricted_normalization_controlled he hp hk
    (fun z hz => second_zero (hU z hz)) (fun z hz => second_zero (e.analytic z hz))
    (by simpa using hr) e.leading e.nonzero
  have heq : staysIn f U = staysIn f A := by
    refine Subset.antisymm ?_ (fun _ hz i => e.encloses (hz i))
    intro z hz i
    by_contra hn
    have h := e.contained (hz (i+1))
    rw [iterate_succ_apply',e.agrees (hz i)] at h
    exact e.exit (show f^[i] z ∈ Aᶜ from hn) h
  rw [heq] at hH
  refine ⟨d,H,⟨hH,hm,b,?_⟩,L,b,hl,μ,p,u,v,hμ,ht,hs,hinv,hz⟩
  have ht' := (hs.infinity.const_mul x).add_const b
  rw [mul_zero,zero_add] at ht'
  exact ht'.congr' (.of_forall fun z => by dsimp only; rw [hl]; ring)

theorem Extension.unrestricted (e : Extension f g A B U x) (hf : Differentiable ℂ f)
    (hp : Piecewise g (first g) (second g) k) (hk : k < 1) (hr : B ⊆ closedBall 0 R) :
    ∃ d H, PrincipalChart f g (staysIn f A) d x k R H := by
  obtain ⟨d,H,h,L,b,he,μ,p,u,v,hd,ht,hs,_⟩ := Extension.unrestricted_controlled e hf hp hk hr
  exact ⟨d,H,h,L,b,he,μ,p,u,v,hd,ht,hs⟩

/-- If the composition is holomorphic, its outer factor has the
same absolute Beltrami ratio as the inner change of variables. -/
theorem inverse_ratio (hl : Small L z) (hp : DifferentiableAt ℝ P (L z))
    (he : DifferentiableAt ℂ (P ∘ L) z) :
    ‖second P (L z)‖ ≤ (1/2) * ‖first P (L z)‖ := by
  have hh := fderiv_comp z hp (hl.smooth.differentiableAt one_ne_zero)
  rw [fderiv_eq_wirtingerPartsCLM, fderiv_eq_wirtingerPartsCLM P,
    fderiv_eq_wirtingerPartsCLM L] at hh
  change wirtingerPartsCLM (first (P ∘ L) z) (second (P ∘ L) z) =
    (wirtingerPartsCLM (first P (L z)) (second P (L z))).comp
      (wirtingerPartsCLM (first L z) (second L z)) at hh
  rw [second_zero he] at hh
  have ha (w : ℂ) : w * first (P ∘ L) z =
      (w * first L z + conj w * second L z) * first P (L z) +
      (conj w * conj (first L z) + w * conj (second L z)) * second P (L z) := by
    have hh' := DFunLike.congr_fun hh w
    simp only [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,
      mul_zero,add_zero,map_add,map_mul,starRingEnd_self_apply] at hh'
    linear_combination hh'
  have h₁ := ha 1
  have h₂ := ha I
  simp only [one_mul,map_one] at h₁
  rw [conj_I] at h₂
  have ht : conj (first L z) * second P (L z) = -(second L z * first P (L z)) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination (h₂ - I * h₁)/2
  have hx := congrArg norm ht
  rw [norm_neg,norm_mul,norm_mul,norm_conj] at hx
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hl.nonzero)
  rw [hx,← mul_assoc,mul_comm ‖first L z‖]
  exact mul_le_mul_of_nonneg_right hl.ratio.le (norm_nonneg _)

/-- Moving the smooth collar changes the distortion only where the
old extension was holomorphic. Thus one bound works for every patch. -/
theorem CollarData.patch_bound (h : CollarData f g K A B U x φ)
    (e : Extension F P (L '' A) B V x) (hF : Differentiable ℂ F) (hf : Differentiable ℂ f)
    (hp : ∀ z ∈ Aᶜ, P (L z) = g z) (hi : EqOn L id (tsupport φ)ᶜ)
    (hl : ∀ z, Small L z) (hk : Piecewise g (first g) (second g) k) :
    Piecewise P (first P) (second P) (max k (1/2)) := by
  obtain ⟨_,_,hd⟩ := Extension.pieces e hF
  refine ⟨hd.continuous,hd.first,hd.second,?_,hd.regular⟩
  intro w
  obtain ⟨z,rfl⟩ := L.surjective w
  rw [NNReal.coe_max,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  by_cases ha : z ∈ A
  · have hh := e.domain.mem_nhds (e.encloses (mem_image_of_mem L ha))
    have hg : DifferentiableAt ℂ P (L z) := (hF _).congr_of_eventuallyEq
      (e.agrees.symm.eventuallyEq_of_mem hh)
    rw [second_zero hg,norm_zero]
    positivity
  have hh : P ∘ L =ᶠ[𝓝 z] g :=
    eventually_of_mem (h.extension.inner.isClosed.isOpen_compl.mem_nhds ha) hp
  by_cases hz : z ∈ tsupport φ
  · have hh' : P ∘ L =ᶠ[𝓝 z] f :=
      hh.trans (h.extension.agrees.symm.eventuallyEq_of_mem
        (h.extension.domain.mem_nhds (h.support hz)))
    exact (inverse_ratio (hl z) (e.smooth.differentiable one_ne_zero _)
      ((hf _).congr_of_eventuallyEq hh')).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hi' := hi.eventuallyEq_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz)
  have he : P =ᶠ[𝓝 z] g := by
    filter_upwards [hh,hi'] with a ha ha'
    simpa only [comp_apply,ha',id] using ha
  have eq : first P z = first g z ∧ second P z = second g z := by
    simp only [first,second,wirtingerDeriv_apply,conjWirtingerDeriv_apply,he.fderiv_eq]
    exact ⟨trivial,trivial⟩
  rw [hi'.eq_of_nhds,id_eq,eq.1,eq.2]
  exact (hk.bound z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end Variation

end LeanLibrary.Tuning
