module

public import LeanLibrary.ComplexDynamics.Tuning.TraceEnergy

/-! Conformal traces under inversion and composition with a deformation of the target. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

theorem identity_trace (hK : IsCompact K) : TraceOn K id := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
  let Ω : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hd : (fderiv ℝ (id : ℂ → ℂ)) = fun _ => ContinuousLinearMap.id ℝ ℂ :=
    funext fun _ => fderiv_id
  refine ⟨Ω,_,hr,continuous_id.continuousOn,hasWeakFDerivOn_of_differentiableOn
    (by rw [hd]; exact continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet)
    (fun _ _ => differentiableAt_id),?_,?_⟩
  · rw [hd]
    exact memLp_const _
  · simp

theorem inverse_trace (h : PlaneQC H) (hk : IsCompact K) (hi : H '' K = U)
    (ht : TraceOn K H) : TraceOn U H.symm := by
  subst U
  have hu := hk.image H.continuous
  exact transition_trace (h:=H) (f:=H.symm) ht (identity_trace hk)
    (h.local_bounds hu.isBounded).2 hk hu (by rintro _ ⟨z,hz,rfl⟩; simpa) isOpen_univ
    (subset_univ _) (fun z _ => H.apply_symm_apply z)

theorem trace_differential (hk : IsCompact K) (h : PlaneQC H) (ht : TraceOn K H) :
    ∀ᵐ z ∂volume, z ∈ K → HasFDerivAt (⇑H) (fderiv ℝ H z) z ∧
      ∀ y, fderiv ℝ H z y = y * fderiv ℝ H z 1 := by
  obtain ⟨C,_,hb⟩ := h.bound
  have hh : Bound H C := fun _ h => (hb _ h).1
  obtain ⟨V,D,hi,_,hw,hm,hcr⟩ := ht
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball 0
  let T : Opens ℂ := ⟨(V : Set ℂ) ∩ ball 0 r,V.isOpen.inter isOpen_ball⟩
  have hu := (hw.mono (show T ≤ V from inter_subset_left)).ae_eq
    (hh.weak (isBounded_ball.subset inter_subset_right)).1
  apply (ae_restrict_iff' hk.measurableSet).mp
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show K ⊆ T from subset_inter hi hr) hu,
    hcr,ae_restrict_of_ae (classical_bound hh)] with z he hz h'
  rw [he] at hz
  exact ⟨h'.1,scalar_differential hz⟩

theorem conformal_post {D : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f (wirtingerPartsCLM a b) z) (hg : HasFDerivAt g D (f z))
    (hD : ∀ w, D w = w * D 1) (hab : ‖b‖ ≤ ‖x‖ * ‖a‖) :
    ‖second (g ∘ f) z‖ ≤ ‖x‖ * ‖first (g ∘ f) z‖ := by
  have he : (D.comp (wirtingerPartsCLM a b)) = wirtingerPartsCLM (a * D 1) (b * D 1) := by
    ext1 w
    rw [ContinuousLinearMap.comp_apply,hD]
    simp only [wirtingerPartsCLM_apply,smul_eq_mul]
    ring
  have heq : wirtingerPartsCLM (first (g ∘ f) z) (second (g ∘ f) z) =
      wirtingerPartsCLM (a * D 1) (b * D 1) :=
    (fderiv_eq_wirtingerPartsCLM (g ∘ f) z).symm.trans ((hg.comp z hf).fderiv.trans he)
  obtain ⟨hl,hr⟩ := wirtingerPartsCLM_inj.mp heq
  rw [hl,hr,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hab (norm_nonneg _)

/-- The target moves by W, a centered principal chart with coefficient
t • μ. The inverse hybrid chart is conformal on the moving target.
Their composition has relative error at most |t| on the fixed set. -/
theorem inverse_motion (hk : k < 1) (hd : Data μ k R)
    (ht : ‖t‖ ≤ 1) (hp : 2 ≤ p) (hG : Solution (t • μ) p G u v)
    (hH : Realizes f K d H) (hi : centered G '' U = filled d) (hu : IsCompact U) :
    ∀ᵐ z ∂volume.restrict U, ‖second ((centered G).trans H.symm) z‖ ≤
      ‖t‖ * ‖first ((centered G).trans H.symm) z‖ := by
  have hg := center_plane (plane_of_solution hG (disk_data hd ht) hk hp)
  have he := inverse_trace hH.plane hH.compact hH.topological.filled_image hH.hybrid.trace
  have hl := trace_differential (filled_compact d) (inverse_plane hH.plane) he
  filter_upwards [ae_restrict_of_ae ((nonsingular hg).ae hl),
    ae_restrict_of_ae (hG.distortion hk (disk_data hd ht) hp),ae_restrict_of_ae hG.equation,
    ae_restrict_of_ae hd.bound,ae_restrict_mem hu.measurableSet] with z hz h1 h2 h3 h4
  obtain ⟨h5,h6⟩ := hz (hi ▸ mem_image_of_mem (centered G) h4)
  refine conformal_post (f:=centered G) (g:=H.symm) (h1.1.sub_const (G 0)) h5 h6 ?_
  rw [h2,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul]
  have hμ : ‖μ z‖ ≤ 1 := h3.trans (by exact_mod_cast hk.le)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hμ) (norm_nonneg _)

end LeanLibrary.Tuning
