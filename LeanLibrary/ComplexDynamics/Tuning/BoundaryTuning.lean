module

public import LeanLibrary.ComplexDynamics.Tuning.InfiniteDomain

/-! The tuning monoid acts faithfully by embeddings of one dense Gδ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ParabolicRoots LeanLibrary.FiniteExceptions
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
open CriticalRay
namespace Root

variable {P Q : Root} {x y z : ℂ} {n : ℕ} {S : Set ℂ}

/-- Tuning on the common boundary domain. -/
def tuned (P : Root) (d : boundaryDomain) : boundaryDomain :=
  ⟨(P.domain_unique d.property.2).choose,
    boundary_invariant d.property (P.domain_unique d.property.2).choose_spec.1⟩

theorem tuned_spec (P : Root) (d : boundaryDomain) : P.Acts (P.tuned d) d :=
  (P.domain_unique d.property.2).choose_spec.1

instance boundaryAction : MulAction Root boundaryDomain where
  smul := tuned
  one_smul d := Subtype.ext (cusp_acts.mp (tuned_spec cusp d))
  mul_smul P Q d := by
    change (P.tune Q).tuned d = P.tuned (Q.tuned d)
    exact Subtype.ext (((P.tune Q).domain_unique d.property.2).unique (tuned_spec _ _)
      ((boundary_composition P Q d.property _).mpr ⟨Q.tuned d,tuned_spec _ _,tuned_spec _ _⟩))

theorem smul_iff (P : Root) (d : boundaryDomain) (x : ℂ) :
    (↑(P • d) : ℂ) = x ↔ P.Acts x d :=
  ⟨fun h => h ▸ (show P.Acts (P • d : boundaryDomain) d from tuned_spec P d),
    fun h => (P.domain_unique d.property.2).unique (tuned_spec P d) h⟩

/-- Approaching any point of the domain, all lifts converge to the
same limit, including lifts of parameters outside the domain. -/
theorem tendsto_smul (P : Root) (d : boundaryDomain) {ι : Type} {l : Filter ι} {C Y : ι → ℂ}
    (he : ∀ᶠ i in l, P.Acts (C i) (Y i)) (ht : Tendsto Y l (𝓝 (d:ℂ))) :
    Tendsto C l (𝓝 (↑(P • d) : ℂ)) := by
  by_cases h : P = cusp
  · subst P
    rw [(smul_iff cusp d d).mpr (cusp_acts.mpr rfl)]
    exact ht.congr' (he.mono fun _ h => (cusp_acts.mp h).symm)
  have hw := (frame h).wake
  apply unique_fiber_limit hw (he.mono fun _ ha => (P.wake_action hw).mp ha) ht
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨(P.wake_action hw).mp (tuned_spec P d),
    fun _ ha => ((smul_iff P d _).mpr ((P.wake_action hw).mpr ha)).symm⟩

instance continuousBoundaryAction : ContinuousConstSMul Root boundaryDomain where
  continuous_const_smul P := by
    rw [continuous_iff_continuousAt]
    intro d
    exact tendsto_subtype_rng.mpr (P.tendsto_smul d
      (.of_forall fun z => P.tuned_spec z) (continuous_subtype_val.tendsto d))

theorem embedding_smul (P : Root) : IsEmbedding (fun d : boundaryDomain => P • d) := by
  by_cases h : P = cusp
  · subst P
    change IsEmbedding (fun d : boundaryDomain => (1 : Root) • d)
    simp only [one_smul]
    exact IsEmbedding.id
  have hw := (frame h).wake
  obtain ⟨T,ht⟩ := boundary_homeomorphism hw
  apply IsEmbedding.of_comp (continuous_const_smul P)
    (show Continuous (Subtype.val : boundaryDomain → ℂ) from continuous_subtype_val)
  have he : (Subtype.val : boundaryDomain → ℂ) ∘ (fun d : boundaryDomain => P • d) =
      Subtype.val ∘ T := by
    funext d
    exact ((ht d _).mpr ((P.wake_action hw).mp (P.tuned_spec d))).symm
  rw [he]
  exact IsEmbedding.subtypeVal.comp T.isEmbedding

/-- At the cusp the action recovers each factor itself. -/
theorem on_root (P Q : Root) : (↑(P • (⟨Q.point,roots_subset ⟨Q,rfl⟩⟩ : boundaryDomain)) : ℂ)
    = (P.tune Q).point :=
  (smul_iff _ _ _).mpr (P.acts_point Q)

instance faithfulBoundaryAction : FaithfulSMul Root boundaryDomain where
  eq_of_smul_eq_smul := by
    intro P Q h
    have hh := congrArg Subtype.val (h ⟨cusp.point,roots_subset ⟨cusp,rfl⟩⟩)
    rw [on_root,on_root,tune_cusp,tune_cusp] at hh
    exact Root.ext hh (order_unique P.parabolic (hh.symm ▸ Q.parabolic))

end Root

end LeanLibrary.Tuning
