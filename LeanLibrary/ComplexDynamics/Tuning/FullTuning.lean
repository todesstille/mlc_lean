module

public import LeanLibrary.ComplexDynamics.Tuning.Homeomorphism
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-! Composition on every parameter and the full tuning action. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.SatelliteNesting
open Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}


variable {α β : ℝ} {w : ℂ} {m : ℕ}

namespace Root

variable {P Q : Root}

theorem projection_exists (P : Root) :
    ∃ f : ℂ → ℂ, ContinuousOn f P.locus ∧ DifferentiableOn ℂ f (interior P.locus) ∧
      ∀ x ∈ P.locus, P.Acts x (f x) := by
  by_cases hn : P = cusp
  · subst P
    exact ⟨id,continuousOn_id,differentiableOn_id,fun _ _ => cusp_acts.mpr rfl⟩
  have hw := (frame hn).wake
  rw [P.locus_eq hw]
  exact ⟨_,continuous_planeParameter hw,holomorphic_straightening hw (planeParameter_spec hw),
    fun _ hx => (P.wake_action hw).mpr (planeParameter_spec hw _ hx)⟩

def project (P : Root) := P.projection_exists.choose

theorem project_spec (P : Root) :
    ContinuousOn P.project P.locus ∧ DifferentiableOn ℂ P.project (interior P.locus) ∧
      ∀ x ∈ P.locus, P.Acts x (P.project x) :=
  P.projection_exists.choose_spec

theorem unique_preimage (P : Root) (hd : d ∈ mandelbrotSet) : ∃! c, P.Acts c d := by
  by_cases hn : P = cusp
  · subst P
    simp [cusp_acts,ExistsUnique]
  simp_rw [P.wake_action (frame hn).wake]
  exact unique_lift (frame hn).wake hd

theorem product_interior (P Q : Root) :
    MapsTo P.project (interior (P.tune Q).locus) (interior Q.locus) := by
  have hi := P.product_subset Q
  have hm := product_maps P Q P.project_spec.1 P.project_spec.2.2
  intro z hz
  have hn := (P.finite_acts (P.project z)).subset
    (show {x ∈ P.locus | P.project x = P.project z} ⊆ _ from
      fun x hx => hx.2 ▸ P.project_spec.2.2 x hx.1)
  have ho := (P.project_spec.2.1.analyticOnNhd isOpen_interior z
    (interior_mono hi hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
      (nonconstant_of_finite (interior_mono hi hz) hn)
  exact mem_interior_iff_mem_nhds.mpr (ho (show P.project ⁻¹' Q.locus ∈ 𝓝 z from
    mem_of_superset (mem_interior_iff_mem_nhds.mp hz) hm))

/-- The two projections agree on the frontier by the boundary tuning
law and on the interior by the maximum principle. -/
theorem project_product (P Q : Root) :
    EqOn (P.tune Q).project (Q.project ∘ P.project) (P.tune Q).locus := by
  let K := (P.tune Q).locus
  have hk : IsCompact K := (P.tune Q).locus_compact
  have hp := P.project_spec
  have hq := Q.project_spec
  have hr := (P.tune Q).project_spec
  have hi := P.product_subset Q
  have hm := product_maps P Q hp.1 hp.2.2
  have hc : closure (interior K) ⊆ K := closure_minimal interior_subset hk.isClosed
  have he : EqOn (P.tune Q).project (Q.project ∘ P.project) (frontier K) := by
    intro x hx
    have hx' := hk.isClosed.frontier_subset hx
    have hb : x ∈ frontier mandelbrotSet :=
      ((locus_frontier (P.tune Q) ▸ hx) : x ∈ K ∩ frontier mandelbrotSet).2
    exact acts_functional (hr.2.2 _ hx') ((frontier_composition P Q hb _).mpr
      ⟨_,hp.2.2 _ (hi hx'),hq.2.2 _ (hm hx')⟩)
  have h₁ : DiffContOnCl ℂ (P.tune Q).project (interior K) := ⟨hr.2.1,hr.1.mono hc⟩
  have h₂ : DiffContOnCl ℂ (Q.project ∘ P.project) (interior K) :=
    ⟨hq.2.1.comp (hp.2.1.mono (interior_mono hi)) (product_interior P Q),
      hq.1.comp (hp.1.mono (hc.trans hi)) (hm.mono_left hc)⟩
  intro x hx
  by_cases hz : x ∈ interior K
  · exact Complex.eqOn_closure_of_eqOn_frontier (hk.isBounded.subset interior_subset)
      h₁ h₂ (he.mono frontier_interior_subset) (subset_closure hz)
  exact he ⟨subset_closure hx,hz⟩

open LeanLibrary.MandelbrotConnected LeanLibrary.ParabolicRoots
open LeanLibrary.BoundaryExtension LeanLibrary.HyperbolicComponents

/-- Composition of inverse straightening relations, with unrestricted
source and all targets in M. -/
theorem full_composition (P Q : Root) (hd : d ∈ mandelbrotSet) (x : ℂ) :
    (P.tune Q).Acts x d ↔ ∃ z, P.Acts x z ∧ Q.Acts z d := by
  have hf (y : ℂ) (hy : (P.tune Q).Acts y d) : ∃ z, P.Acts y z ∧ Q.Acts z d := by
    have hm : y ∈ (P.tune Q).locus := ⟨d,hd,hy⟩
    have he := (acts_functional hy ((P.tune Q).project_spec.2.2 _ hm)).trans
      (project_product P Q hm)
    exact ⟨_,P.project_spec.2.2 _ (P.product_subset Q hm),he.symm ▸
      Q.project_spec.2.2 _ (product_maps P Q P.project_spec.1 P.project_spec.2.2 hm)⟩
  refine ⟨hf x,?_⟩
  rintro ⟨z,hx,hz⟩
  obtain ⟨y,hy,_⟩ := (P.tune Q).unique_preimage hd
  obtain ⟨a,ha,ha'⟩ := hf y hy
  obtain rfl := (Q.unique_preimage hd).unique hz ha'
  have hm := Q.locus_subset (show z ∈ Q.locus from ⟨d,hd,hz⟩)
  exact (P.unique_preimage hm).unique ha hx ▸ hy

/-- Tuning by a root, defined simultaneously on the whole Mandelbrot set. -/
def onM (P : Root) (y : mandelbrotSet) : mandelbrotSet :=
  ⟨(P.unique_preimage y.property).exists.choose,
    P.locus_subset ⟨y,y.property,(P.unique_preimage y.property).exists.choose_spec⟩⟩

theorem onM_spec (P : Root) (y : mandelbrotSet) : P.Acts (P.onM y) y :=
  (P.unique_preimage y.property).exists.choose_spec

theorem onM_iff (P : Root) (y : mandelbrotSet) (x : ℂ) :
    (P.onM y : ℂ) = x ↔ P.Acts x y :=
  ⟨fun h => h ▸ P.onM_spec y,fun h => (P.unique_preimage y.property).unique (P.onM_spec y) h⟩

theorem range_onM (P : Root) : range (fun y => (P.onM y : ℂ)) = P.locus := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.property,P.onM_spec y⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,hy⟩,(P.onM_iff _ _).mpr h⟩

theorem onM_wake (P : Root) (hw : WakeData α β m P.point) (d : mandelbrotSet) :
    (P.onM d : ℂ) = (straighteningHomeomorph hw).symm d :=
  (P.onM_iff _ _).mpr ((P.wake_action hw).mpr (tuning_spec hw d))

theorem continuous_onM (P : Root) : Continuous P.onM := by
  by_cases hn : P = cusp
  · subst P
    rw [show cusp.onM = id from funext fun y => Subtype.ext (cusp_acts.mp (cusp.onM_spec y))]
    exact continuous_id
  apply continuous_induced_rng.mpr
  rw [show Subtype.val ∘ P.onM = Subtype.val ∘ (straighteningHomeomorph
    (frame hn).wake).symm from funext (P.onM_wake (frame hn).wake)]
  exact continuous_subtype_val.comp (Homeomorph.continuous _)

theorem closedEmbedding_onM (P : Root) : IsClosedEmbedding P.onM := by
  let _ : CompactSpace ↥mandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrotSet
  refine P.continuous_onM.isClosedEmbedding ?_
  intro x y he
  exact Subtype.ext (acts_functional (P.onM_spec x) (he.symm ▸ P.onM_spec y))

theorem onM_comp (P Q : Root) : (P.tune Q).onM = P.onM ∘ Q.onM := by
  funext y
  exact Subtype.ext (((P.tune Q).onM_iff y _).mpr ((full_composition P Q y.property _).mpr
    ⟨_,P.onM_spec _,Q.onM_spec y⟩))

theorem onM_root (P Q : Root) (hq : Q.point ∈ mandelbrotSet) :
    (P.onM ⟨Q.point,hq⟩ : ℂ) = (P.tune Q).point :=
  (P.onM_iff _ _).mpr (P.acts_point Q)

theorem onM_cusp (P : Root) :
    (P.onM ⟨1/4,cusp_parameter⟩ : ℂ) = P.point :=
  (P.onM_root cusp cusp_parameter).trans (congrArg point P.tune_cusp)

theorem onM_injective : Injective onM := by
  intro P Q h
  exact point_injective (P.onM_cusp.symm.trans ((congrArg Subtype.val
    (congrFun h ⟨_,cusp_parameter⟩)).trans Q.onM_cusp))

theorem onM_unit : cusp.onM = id :=
  funext fun y => Subtype.ext (cusp_acts.mp (cusp.onM_spec y))

theorem onM_agrees (P : Root) (y : ↥(frontier mandelbrotSet)) :
    (P.onM ⟨y,isClosed_mandelbrotSet.frontier_subset y.property⟩ : ℂ) = P.onFrontier y :=
  (P.onM_iff _ _).mpr (P.onFrontier_spec y)

instance fullAction : MulAction Root ↥mandelbrotSet where
  smul := onM
  one_smul d := congrFun onM_unit d
  mul_smul P Q d := congrFun (P.onM_comp Q) d

instance continuousFullAction : ContinuousConstSMul Root ↥mandelbrotSet where
  continuous_const_smul := continuous_onM

instance faithfulFullAction : FaithfulSMul Root ↥mandelbrotSet where
  eq_of_smul_eq_smul h := onM_injective (funext h)

/-- Milnor, Theorem 8.2, with portraits indexed by the marked roots
and the identity represented by the cusp. The map is characterized
by the actual hybrid straightening on any choice of marked wake.
No local connectivity or density of hyperbolicity is assumed. -/
theorem milnor_8_2 :
    (∀ P : Root, IsClosedEmbedding P.onM ∧
      range (fun y => (P.onM y : ℂ)) = P.locus ∧
      (P.onM ⟨1/4,cusp_parameter⟩ : ℂ) = P.point ∧
      ∀ {α β : ℝ} {m : ℕ}, WakeData α β m P.point →
        range (fun y => (P.onM y : ℂ)) = returnLocus α β m P.point ∧
        ∀ (y : mandelbrotSet) (x : ℂ), (P.onM y : ℂ) = x ↔ StraightensTo α β m P.point x y) ∧
    cusp.onM = id ∧
    (∀ P Q : Root, ∃! X : Root, X.onM = P.onM ∘ Q.onM) ∧
    (∀ P Q : Root, (P.tune Q).onM = P.onM ∘ Q.onM) ∧
    Nonempty (FreeMonoid {P : Root // P.Atom} ≃* Root) ∧
    ∃ P Q : Root, P.tune Q ≠ Q.tune P := by
  refine ⟨fun P => ⟨P.closedEmbedding_onM,P.range_onM,P.onM_cusp,?_⟩,
    onM_unit,fun P Q => ⟨_,P.onM_comp Q,fun X h => onM_injective (h.trans
      (P.onM_comp Q).symm)⟩,onM_comp,⟨freeTuning⟩,noncommuting⟩
  intro α β m hw
  exact ⟨P.range_onM.trans (P.locus_eq hw),
    fun y x => (P.onM_iff y x).trans (P.wake_action hw)⟩

end Root

end LeanLibrary.Tuning
