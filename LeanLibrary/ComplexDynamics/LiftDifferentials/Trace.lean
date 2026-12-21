module

public import LeanLibrary.ComplexDynamics.PeriodDefect.Result
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! Part I §§6–7. Weak derivatives of the logarithmic lift in conformal charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDifferentials

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

/-- Local weak regularity with vanishing antiholomorphic component
on an arbitrary marked set. -/
def Local (F : ℂ → ℂ) (K : Set ℂ) (z : ℂ) : Prop :=
  ∃ (W : Opens ℂ) (E : ℂ → ℂ →L[ℝ] ℂ), z ∈ W ∧ HasWeakFDerivOn volume W F E ∧
    ∀ᵐ w ∂volume.restrict (W : Set ℂ), w ∈ K → E w 1 + I * E w I = 0

theorem global_weak (h : ∀ z, Local F K z) :
    ∃ E, HasWeakFDerivOn volume ⊤ F E ∧ ∀ᵐ z : ℂ, z ∈ K → bar E z = 0 := by
  choose W D hW hD hK using h
  obtain ⟨E,hE⟩ : ∃ E, HasWeakFDerivOn volume ⊤ F E :=
    exists_hasWeakFDerivOn_iff_locally.mpr fun x _ => ⟨W x,hW x,D x,hD x⟩
  have hh (x : ℂ) : ∀ᵐ z : ℂ, z ∈ W x → z ∈ K → bar E z = 0 := by
    apply (ae_restrict_iff' (W x).isOpen.measurableSet).mp
    filter_upwards [hK x,(hE.mono (show W x ≤ ⊤ from le_top)).ae_eq (hD x)]
      with z hz he hk
    simp only [bar,he,smul_eq_mul,hz hk,smul_zero]
  obtain ⟨T,ht,hu⟩ := isLindelof_univ.elim_countable_subcover (fun x => (W x : Set ℂ))
    (fun x => (W x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hW x⟩)
  refine ⟨E,hE,?_⟩
  filter_upwards [(ae_ball_iff ht).mpr (fun x _ => hh x)] with z hz hk
  obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hu (mem_univ z))
  exact hz x hx hz' hk

theorem chart_local (h : ∀ w : ℂ, QCOn {w} Φ) (ht : TraceOn K Φ) (hk : IsCompact K)
    (z : ℂ) : Local Φ K z := by
  by_cases hz : z ∈ K
  · obtain ⟨W,D,hw,_,hd,_,he⟩ := ht
    exact ⟨W,D,hw hz,hd,ae_restrict_of_ae
      ((ae_restrict_iff' hk.isClosed.measurableSet).mp he)⟩
  obtain ⟨W,D,_,hw,_,_,hd,_⟩ := h z
  let V : Opens ℂ := ⟨(W:Set ℂ) \ K, W.isOpen.sdiff hk.isClosed⟩
  refine ⟨V,D,⟨hw (mem_singleton _),hz⟩,hd.mono (show V ≤ W from sdiff_subset),?_⟩
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with w hw' hk'
  exact (hw'.2 hk').elim

theorem inverse_trace (h : PlaneQC Φ) (ht : TraceOn K Φ) (hk : IsCompact K) :
    TraceOn (Φ '' K) Φ.symm := by
  have hi := hk.image Φ.continuous
  exact transition_trace (f:=⇑Φ.symm) (g:=id) ht (LeanLibrary.Tuning.identity_trace hk) (h.local_bounds hi.isBounded).2
    hk hi (by rintro _ ⟨x,hx,rfl⟩;simpa using hx) isOpen_univ (subset_univ _)
    (fun _ _ => Φ.apply_symm_apply _)

end LeanLibrary.LiftDifferentials
