module

public import LeanLibrary.ComplexDynamics.Tuning.Composition

/-! Uniqueness of the parameter and of Julia markings without a hybrid trace assumption. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.GermTransfer

theorem qc_fixes_julia (hc : c ∈ mandelbrotSet) (hg : PlaneQC G)
    (he : Straightens (quadraticMap c) (filled c) c G) :
    EqOn G id (Dynamics.juliaSet (quadraticMap c)) := by
  obtain ⟨A,hA,h1,heq⟩ := conjugacy_disk hg hc he
  obtain ⟨_,⟨p,u,v,_,hs⟩,hf⟩ := hA.data 1 (by simp)
  let F := centered (A 1)
  have hc' : F c = c := h1
  change Semiconj F (quadraticMap c) (quadraticMap (F c)) at hf
  rw [hc'] at hf
  obtain ⟨B,hb⟩ := displacement_bound hs.continuous hs.infinity
  have hh : ∀ z, ‖F z-z‖ ≤ B + ‖A 1 0‖ := by
    intro z
    rw [show F z-z = (A 1 z-z)-A 1 0 by unfold F; rw [center_apply]; ring]
    exact (norm_sub_le _ _).trans (add_le_add_left (hb z) _)
  obtain ⟨l,hl,hl'⟩ := direct_bounded F.continuous F.injective hh
  have hdata : GermData c univ F := by
    refine ⟨isOpen_univ,subset_univ _,F.continuous.continuousOn,?_,?_,fun z _ => hf z,
      l,hl.mono inter_subset_right,fun z hz => hl' z hz.2⟩
    · simpa only [F,center_apply,sub_self] using critical_filled hc
    · intro z hz
      apply outside_iff.mpr
      intro h'
      rw [← centered_filled hf] at h'
      exact outside_iff.mp hz.2 (F.injective.mem_set_image.mp h')
  intro z hz
  have hu : z ∈ filled c := by
    rw [← boundary_eq_julia] at hz
    exact (filled_compact c).isClosed.frontier_subset hz
  exact (heq hu).symm.trans (fixes_julia hc hdata hz)

theorem transition_conjugacy (hh : Straightens f K c H) (hg : Straightens f K d G) :
    Straightens (quadraticMap c) (filled c) d (H.symm.trans G) := by
  constructor
  · rw [← hh.filled_image,image_image,
      show (fun z => (H.symm.trans G) (H z)) = ⇑G from funext fun _ => by simp,hg.filled_image]
  obtain ⟨U,hu,hi,hf⟩ := hh.conjugates
  obtain ⟨V,hv,hj,he⟩ := hg.conjugates
  refine ⟨H '' (U ∩ V),H.isOpenMap _ (hu.inter hv),?_,?_⟩
  · rw [← hh.filled_image]
    exact image_mono (subset_inter hi hj)
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  rw [← hf z hz]
  simpa only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using he z hz'

theorem julia_markings (hc : c ∈ mandelbrotSet) (hh : PlaneQC H) (hg : PlaneQC G)
    (hH : Straightens f K c H) (hG : Straightens f K c G) :
    ∀ z, H z ∈ Dynamics.juliaSet (quadraticMap c) → H z = G z := by
  intro z hz
  have he := qc_fixes_julia hc (transition_plane hh hg) (transition_conjugacy hH hG) hz
  simpa using he.symm

/-- In particular, even a nonhybrid QC limit chart identifies both the
parameter and all Julia markings at every boundary target. -/
theorem boundary_charts (hc : c ∈ frontier mandelbrotSet) (hh : PlaneQC H) (hg : PlaneQC G)
    (hH : Straightens f K c H) (hG : Straightens f K d G) :
    c = d ∧ ∀ z, H z ∈ Dynamics.juliaSet (quadraticMap c) → H z = G z := by
  obtain rfl := boundary_rigidity hc (transition_plane hh hg) (transition_conjugacy hH hG)
  exact ⟨rfl,julia_markings (isClosed_mandelbrotSet.closure_eq ▸ hc.1) hh hg hH hG⟩

end LeanLibrary.Tuning
