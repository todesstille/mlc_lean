module

public import LeanLibrary.ComplexDynamics.Tuning.EscapeIndex
public import LeanLibrary.ComplexDynamics.Tuning.BoundaryTuning

/-! Straightening on the entire frontier of the return locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
variable {α β : ℝ} {w c d : ℂ} {m : ℕ} {U : Set ℂ}

/-- Local surjectivity relative to M holds at each non-root boundary source,
including for nearby interior targets. -/
theorem StraightensTo.lifts_near_frontier (h : StraightensTo α β m w c d)
    (hw : WakeData α β m w) (hc : c ∈ frontier mandelbrotSet) (hn : c ≠ w)
    (hu : U ∈ 𝓝 c) :
    ∀ᶠ y in 𝓝 d, y ∈ mandelbrotSet → ∃ t ∈ U, StraightensTo α β m w t y :=
  h.local_lifts hw hc (Variation.positive_exterior hw (h.source hw) hn) hu

/-- Uniqueness among boundary sources, with no exception at the root. -/
theorem unique_boundary_lift (hw : WakeData α β m w) (hd : d ∈ frontier mandelbrotSet) :
    ∃! c, c ∈ frontier mandelbrotSet ∧ StraightensTo α β m w c d :=
  boundary_unique_of_positive_exterior hw (fun _ hc hn => Variation.positive_exterior hw
    ((return_locus_compact hw).1.isClosed.frontier_subset hc) hn) hd

/-- The canonical straightening is a homeomorphism on the entire frontier.
This does not assert that every lift of a frontier target is on the frontier. -/
def frontierStraightening (hw : WakeData α β m w) :
    ↥(frontier (returnLocus α β m w)) ≃ₜ ↥(frontier mandelbrotSet) :=
  let hs := (return_locus_compact hw).1.isClosed.frontier_subset
  let i : ↥(frontier (returnLocus α β m w)) → ↥(returnLocus α β m w) :=
    fun x => ⟨x,hs x.property⟩
  let hb : ∀ x : ↥(frontier (returnLocus α β m w)), (x:ℂ) ∈ frontier mandelbrotSet :=
    fun x => (show (x:ℂ) ∈ returnLocus α β m w ∩ frontier mandelbrotSet by
      rw [← return_frontier hw]; exact x.property).2
  let f : ↥(frontier (returnLocus α β m w)) → ↥(frontier mandelbrotSet) :=
    fun x => ⟨parameter hw (i x),(parameter_spec hw (i x)).frontier_target hw (hb x)⟩
  let hf : Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply (unique_boundary_lift hw (f x).property).unique ⟨hb x,parameter_spec hw (i x)⟩
      rw [he]
      exact ⟨hb y,parameter_spec hw (i y)⟩
    · intro y
      obtain ⟨c,⟨hc,he⟩,_⟩ := unique_boundary_lift hw y.property
      let x : ↥(frontier (returnLocus α β m w)) :=
        ⟨c,by rw [return_frontier hw]; exact ⟨he.source hw,hc⟩⟩
      exact ⟨x,Subtype.ext ((parameter_spec hw (i x)).unique hw he)⟩
  letI : CompactSpace ↥(frontier (returnLocus α β m w)) :=
    isCompact_iff_compactSpace.mp ((return_locus_compact hw).1.of_isClosed_subset isClosed_frontier hs)
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hf)
    ((continuous_subtype_val.comp ((continuous_straightening hw).comp
      (show Continuous i from continuous_subtype_val.subtype_mk _))).subtype_mk _)

theorem frontierStraightening_spec (hw : WakeData α β m w)
    (c : ↥(frontier (returnLocus α β m w))) :
    StraightensTo α β m w c (frontierStraightening hw c) :=
  parameter_spec hw ⟨c,(return_locus_compact hw).1.isClosed.frontier_subset c.property⟩

namespace Root

local notation "Edge" => (frontier mandelbrotSet)
variable {P Q : Root} {x y z : ℂ}

theorem acts_frontier (hx : x ∈ frontier mandelbrotSet) (he : P.Acts x y) :
    y ∈ frontier mandelbrotSet := by
  by_cases hn : P = cusp
  · subst P
    exact cusp_acts.mp he ▸ hx
  have hw := (frame hn).wake
  exact ((P.wake_action hw).mp he).frontier_target hw hx

theorem frontier_unique (P : Root) (hy : y ∈ frontier mandelbrotSet) :
    ∃! x, x ∈ frontier mandelbrotSet ∧ P.Acts x y := by
  by_cases hn : P = cusp
  · subst P
    exact ⟨y,⟨hy,cusp_acts.mpr rfl⟩,fun _ h => cusp_acts.mp h.2⟩
  have hw := (frame hn).wake
  simp_rw [P.wake_action hw]
  exact unique_boundary_lift hw hy

/-- Inverse straightening, with both parameters on the boundary. -/
def onFrontier (P : Root) (y : Edge) : Edge :=
  ⟨(P.frontier_unique y.property).choose,(P.frontier_unique y.property).choose_spec.1.1⟩

theorem onFrontier_spec (P : Root) (y : Edge) : P.Acts (P.onFrontier y) y :=
  (P.frontier_unique y.property).choose_spec.1.2

theorem onFrontier_iff (P : Root) (y : Edge) (x : Edge) :
    P.onFrontier y = x ↔ P.Acts x y :=
  ⟨fun h => h ▸ P.onFrontier_spec y,fun h => Subtype.ext
    ((P.frontier_unique y.property).unique ⟨(P.onFrontier y).property,P.onFrontier_spec y⟩
      ⟨x.property,h⟩)⟩

theorem onFrontier_eq (P : Root) (hw : WakeData α β m P.point) (y : Edge) :
    (P.onFrontier y : ℂ) = (frontierStraightening hw).symm y := by
  let c := (frontierStraightening hw).symm y
  have hh : (c:ℂ) ∈ returnLocus α β m P.point ∩ frontier mandelbrotSet := by
    rw [← return_frontier hw]
    exact c.property
  apply congrArg Subtype.val ((P.onFrontier_iff y ⟨c,hh.2⟩).mpr _)
  apply (P.wake_action hw).mpr
  simpa only [c,Homeomorph.apply_symm_apply] using frontierStraightening_spec hw c

theorem continuous_onFrontier (P : Root) : Continuous P.onFrontier := by
  by_cases h : P = cusp
  · subst P
    have hh : cusp.onFrontier = id := funext fun y => Subtype.ext
      (cusp_acts.mp (cusp.onFrontier_spec y))
    rw [hh]
    exact continuous_id
  apply continuous_induced_rng.mpr
  rw [show (Subtype.val ∘ P.onFrontier) = Subtype.val ∘ (frontierStraightening
    (frame h).wake).symm from funext (P.onFrontier_eq (frame h).wake)]
  exact continuous_subtype_val.comp (Homeomorph.continuous _)

theorem closedEmbedding_onFrontier (P : Root) : IsClosedEmbedding P.onFrontier := by
  let _ : CompactSpace Edge := isCompact_iff_compactSpace.mp
    (isCompact_mandelbrotSet.of_isClosed_subset isClosed_frontier
      isClosed_mandelbrotSet.frontier_subset)
  refine P.continuous_onFrontier.isClosedEmbedding ?_
  intro x y he
  exact Subtype.ext (acts_functional (P.onFrontier_spec x) ((P.onFrontier_iff y _).mp he.symm))

theorem onFrontier_root (P Q : Root) :
    (P.onFrontier ⟨Q.point,root_enters_frontier Q.parabolic⟩ : ℂ) = (P.tune Q).point :=
  congrArg Subtype.val ((P.onFrontier_iff _ ⟨_,root_enters_frontier (P.tune Q).parabolic⟩).mpr
    (P.acts_point Q))

/-- Associativity on the entire frontier. The calculation on roots
extends by continuity, without taking any limits of interior lifts. -/
theorem onFrontier_comp (P Q : Root) :
    (P.tune Q).onFrontier = P.onFrontier ∘ Q.onFrontier := by
  let r : Root → Edge := fun R => ⟨R.point,root_enters_frontier R.parabolic⟩
  have hd : DenseRange r := by
    intro x
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,← range_comp,
      show (Subtype.val ∘ r) = point from rfl,closure_roots]
    exact x.property
  have he (A B : Root) : A.onFrontier (r B) = r (A.tune B) := Subtype.ext (A.onFrontier_root B)
  apply hd.equalizer (continuous_onFrontier _) (P.continuous_onFrontier.comp Q.continuous_onFrontier)
  funext R
  simp only [comp_apply,he,tune_assoc]

theorem frontier_composition (P Q : Root) (hx : x ∈ frontier mandelbrotSet) (y : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y := by
  constructor
  · intro h
    let d : Edge := ⟨y,acts_frontier hx h⟩
    refine ⟨Q.onFrontier d,(P.onFrontier_iff _ ⟨x,hx⟩).mp ?_,Q.onFrontier_spec d⟩
    rw [← comp_apply (f:=P.onFrontier) (g:=Q.onFrontier),← onFrontier_comp]
    exact ((P.tune Q).onFrontier_iff _ _).mpr h
  rintro ⟨z,h,h'⟩
  let b : Edge := ⟨z,acts_frontier hx h⟩
  let d : Edge := ⟨y,acts_frontier b.property h'⟩
  apply ((P.tune Q).onFrontier_iff d ⟨x,hx⟩).mp
  rw [onFrontier_comp,comp_apply,(Q.onFrontier_iff d b).mpr h']
  exact (P.onFrontier_iff b _).mpr h

instance frontierAction : MulAction Root Edge where
  smul := onFrontier
  one_smul d := Subtype.ext (cusp_acts.mp (onFrontier_spec cusp d))
  mul_smul P Q d := congrFun (P.onFrontier_comp Q) d

instance continuousFrontierAction : ContinuousConstSMul Root Edge where
  continuous_const_smul := continuous_onFrontier

instance faithfulFrontierAction : FaithfulSMul Root Edge where
  eq_of_smul_eq_smul := by
    intro P Q h
    have hh := (P.onFrontier_root cusp).symm.trans ((congrArg Subtype.val
      (h ⟨cusp.point,root_enters_frontier cusp.parabolic⟩)).trans (Q.onFrontier_root cusp))
    rw [tune_cusp,tune_cusp] at hh
    exact Root.ext hh (order_unique P.parabolic (hh.symm ▸ Q.parabolic))

/-- The extension agrees with the earlier action, whose domain
also guarantees uniqueness among unrestricted lifts. -/
theorem onFrontier_agrees (P : Root) (y : boundaryDomain) :
    (P.onFrontier ⟨y,y.property.1⟩ : ℂ) = (↑(P • y) : ℂ) :=
  ((P.smul_iff y _).mpr (P.onFrontier_spec ⟨y,y.property.1⟩)).symm

end Root

end LeanLibrary.Tuning
