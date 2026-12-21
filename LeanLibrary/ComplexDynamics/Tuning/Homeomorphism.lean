module

public import LeanLibrary.ComplexDynamics.Tuning.LargestFiber
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-! The full straightening homeomorphism for the marked return locus. -/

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

/-- Any representative of straightening is holomorphic throughout the
interior, including any hypothetical nonhyperbolic components. -/
theorem holomorphic_straightening (hw : WakeData α β m w)
    (he : ∀ t ∈ returnLocus α β m w, StraightensTo α β m w t (f t)) :
    DifferentiableOn ℂ f (interior (returnLocus α β m w)) := by
  intro t ht
  have hn : t ≠ w := fun h => (vertex_frontier hw).2 (h ▸
    ((return_interior hw ▸ ht : t ∈ returnLocus α β m w ∩ interior mandelbrotSet).2))
  obtain ⟨S,σ,J,M,Y,g,A,B,W,x,k,R,s,hp,h⟩ :=
    family_with_seam_controlled hw (interior_subset ht) hn
  have ho := h.domain.inter (isOpen_interior (s:=returnLocus α β m w))
  have hd := parameter_holomorphic h s hp ho inter_subset_left
    (inter_subset_right.trans interior_subset)
  have he' : EqOn f σ (S ∩ interior (returnLocus α β m w)) := fun u hu =>
    (he u (interior_subset hu.2)).unique hw (h.agrees u hu.1 (interior_subset hu.2))
  exact ((hd.congr he').differentiableAt (ho.mem_nhds ⟨s.center,ht⟩)).differentiableWithinAt

theorem straightening_injective (hw : WakeData α β m w)
    (hf : ContinuousOn f (returnLocus α β m w))
    (he : ∀ t ∈ returnLocus α β m w, StraightensTo α β m w t (f t)) :
    InjOn f (returnLocus α β m w) := by
  have hd := holomorphic_straightening hw he
  have hn (z) : {x ∈ returnLocus α β m w | f x = z}.Finite :=
    (finite_straightening_fiber hw z).subset fun x h => h.2 ▸ he x h.1
  apply largest_fiber (return_locus_compact hw).1 hf hd hn
  intro x hx y hy heq hxy
  by_contra hb
  have hxb : x ∈ frontier mandelbrotSet :=
    ⟨subset_closure ((return_locus_compact hw).2.1 hx).1,fun h => hb (by
      rw [return_interior hw]; exact ⟨hx,h⟩)⟩
  have ht := (he x hx).frontier_target hw hxb
  have hyb : y ∈ frontier mandelbrotSet := by
    refine ⟨subset_closure ((return_locus_compact hw).2.1 hy).1,fun h => ht.2 ?_⟩
    have hi : y ∈ interior (returnLocus α β m w) := by rw [return_interior hw]; exact ⟨hy,h⟩
    have ho := (hd.analyticOnNhd isOpen_interior y hi).eventually_constant_or_nhds_le_map_nhds
      |>.resolve_left (nonconstant_of_finite hi (hn _))
    rw [heq]
    apply mem_interior_iff_mem_nhds.mpr
    exact ho (show f ⁻¹' mandelbrotSet ∈ 𝓝 y from mem_of_superset
      (mem_interior_iff_mem_nhds.mp hi) (fun z hz => (he z hz).target hw))
  exact hxy ((unique_boundary_lift hw ht).unique ⟨hxb,he x hx⟩ ⟨hyb,heq.symm ▸ he y hy⟩)

/-- The extension by zero is only a way to state plane derivative results.
No regularity of this representative off the locus is asserted. -/
def planeParameter (hw : WakeData α β m w) (t : ℂ) : ℂ := by
  classical
  exact if h : t ∈ returnLocus α β m w then parameter hw ⟨t,h⟩ else 0

theorem planeParameter_eq (hw : WakeData α β m w) (t : returnLocus α β m w) :
    planeParameter hw t = parameter hw t := by simp [planeParameter,t.property]

theorem planeParameter_spec (hw : WakeData α β m w) (t : ℂ) (ht : t ∈ returnLocus α β m w) :
    StraightensTo α β m w t (planeParameter hw t) :=
  (planeParameter_eq hw ⟨t,ht⟩).symm ▸ parameter_spec hw ⟨t,ht⟩

theorem continuous_planeParameter (hw : WakeData α β m w) :
    ContinuousOn (planeParameter hw) (returnLocus α β m w) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [show (returnLocus α β m w).domRestrict (planeParameter hw) =
    Subtype.val ∘ parameter hw from funext (planeParameter_eq hw)]
  exact continuous_subtype_val.comp (continuous_straightening hw)

theorem parameter_bijective (hw : WakeData α β m w) : Bijective (parameter hw) := by
  refine ⟨fun x y h => Subtype.ext ?_,parameter_surjective hw⟩
  apply straightening_injective hw (continuous_planeParameter hw)
    (planeParameter_spec hw) x.property y.property
  rw [planeParameter_eq,planeParameter_eq,h]

/-- Milnor 8.2 for any marked wake, in the straightening direction. -/
def straighteningHomeomorph (hw : WakeData α β m w) :
    returnLocus α β m w ≃ₜ mandelbrotSet :=
  letI : CompactSpace ↥(returnLocus α β m w) :=
    isCompact_iff_compactSpace.mp (return_locus_compact hw).1
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ (parameter_bijective hw))
    (continuous_straightening hw)

theorem tuning_spec (hw : WakeData α β m w) (d : mandelbrotSet) :
    StraightensTo α β m w ((straighteningHomeomorph hw).symm d) d := by
  have hh := (straighteningHomeomorph hw).apply_symm_apply d
  exact (parameter_iff hw _).mp (congrArg Subtype.val hh)

theorem unique_lift (hw : WakeData α β m w) (hd : d ∈ mandelbrotSet) :
    ∃! c, StraightensTo α β m w c d := by
  refine ⟨_,tuning_spec hw ⟨d,hd⟩,fun c hc => ?_⟩
  have he : parameter hw ⟨c,hc.source hw⟩ = ⟨d,hd⟩ :=
    Subtype.ext ((parameter_iff hw _).mpr hc)
  exact congrArg Subtype.val ((parameter_bijective hw).1
    (he.trans ((straighteningHomeomorph hw).apply_symm_apply _).symm))

end LeanLibrary.Tuning
