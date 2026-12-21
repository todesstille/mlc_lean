module

public import LeanLibrary.ComplexDynamics.Tuning.FiniteStages
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Regular branches of the polynomial and exterior parts of a moving return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.ReturnFilledSet LeanLibrary.MarkedStraightening
open LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.QuadraticContact

variable {α β : ℝ} {w : ℂ} {m n : ℕ} {A W : Set ℂ}
  {Y : ℂ → ℂ → ℂ} {J M : ℂ → ℂ ≃ₜ ℂ}

theorem InvertibleNear.congr (h : InvertibleNear F c z)
    (he : uncurry G =ᶠ[𝓝 (c,z)] uncurry F) : InvertibleNear G c z := by
  obtain ⟨A,h⟩ := h
  refine ⟨A,h.forward.congr he.symm,?_,?_⟩
  · filter_upwards [h.left,he] with q hq hq'
    exact (congrArg (A q.1) hq').trans hq
  have he' : G c z = F c z := he.eq_of_nhds
  rw [he']
  have ht : Tendsto (fun p : ℂ × ℂ => (p.1,A p.1 p.2)) (𝓝 (c,F c z)) (𝓝 (c,z)) := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => (p.1,A p.1 p.2)) (c,F c z) :=
      continuousAt_fst.prodMk h.right.self_of_nhds.1
    have h' : A c (F c z) = z := h.left.self_of_nhds
    simpa only [h'] using hh.tendsto
  filter_upwards [h.right,ht.eventually he] with p hp hp'
  exact ⟨hp.1,hp'.trans hp.2⟩

theorem constant_inverse (hg : ContDiff ℝ 1 g) (hz : 0 < (fderiv ℝ g z).det) :
    InvertibleNear (fun _ => g) c z := by
  obtain ⟨D,hD⟩ := parts_invertible (parts_lt hz)
  have he : fderiv ℝ g z = D := (fderiv_eq_wirtingerPartsCLM g z).trans hD.symm
  have ht := hg.hasStrictFDerivAt (x:=z) one_ne_zero
  rw [he] at ht
  let e := ht.toOpenPartialHomeomorph g
  have hm : z ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨fun _ => e.symm,hg.continuous.continuousAt.comp continuousAt_snd,?_,?_⟩
  · exact (continuousAt_snd.eventually (e.open_source.eventually_mem hm)).mono fun _ h => e.left_inv h
  filter_upwards [continuousAt_snd.eventually (e.open_target.eventually_mem (e.map_source hm))]
    with p hp
  exact ⟨(e.continuousAt_symm hp).comp continuousAt_snd,e.right_inv hp⟩

theorem power_inverse (h : deriv ((quadraticMap c)^[n]) z ≠ 0) :
    InvertibleNear (fun t => (quadraticMap t)^[n]) c z := by
  induction n generalizing z with
  | zero => exact ⟨fun _ => id,continuousAt_snd,.of_forall fun _ => rfl,
      .of_forall fun _ => ⟨continuousAt_snd,rfl⟩⟩
  | succ n ih =>
    rw [iterate_succ,deriv_comp _ ((differentiable_quadraticMap c).iterate n _)
      (differentiable_quadraticMap c _)] at h
    have hi : InvertibleNear quadraticMap c z := by
      have hh := constant_inverse (c:=c)
        (show ContDiff ℝ 1 (quadraticMap c) by unfold quadraticMap; fun_prop)
        (analytic_det (differentiable_quadraticMap c z) (right_ne_zero_of_mul h))
      have ht : InvertibleNear (fun t w => w + (t - c)) c (quadraticMap c z) := by
        refine ⟨fun t w => w - (t - c),?_,.of_forall fun _ => add_sub_cancel_right _ _,
          .of_forall fun _ => ⟨?_,sub_add_cancel _ _⟩⟩ <;> unfold uncurry <;> fun_prop
      apply (hh.comp ht).congr
      filter_upwards with p
      change p.2 ^ 2 + p.1 = p.2 ^ 2 + c + (p.1 - c)
      ring
    exact hi.comp (ih (z:=quadraticMap c z) (left_ne_zero_of_mul h))

theorem power_analytic (n : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (uncurry (fun t => (quadraticMap t)^[n])) p := by
  induction n with
  | zero => exact analyticAt_snd
  | succ n ih =>
    simp only [iterate_succ']
    exact (ih.pow 2).add analyticAt_fst

variable (h : ParameterFamily α β m w S f J M Y g A B W x k R)
  (s : MovingSeam m c S J Y A W)

include h s in
theorem seam_forward (ht : t ∈ S) :
    ContinuousAt (fun p : ℂ × ℂ => J p.1 p.2) (t,z) := by
  have ha := ((h.analytic z).differentiableAt (h.domain.mem_nhds ht)).continuousAt
  have hb : ContinuousAt (fun p : ℂ × ℂ => J p.1 z) (t,z) := ha.comp_of_eq continuousAt_fst rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [continuousAt_fst.eventually (h.domain.eventually_mem ht),
    Metric.tendsto_nhds.mp hb.tendsto (ε/2) (by positivity),
    Metric.tendsto_nhds.mp continuousAt_snd.tendsto (ε/4) (by positivity)] with p hp h₁ h₂
  have hh := LocalDegree.close_secant (s.small _ hp) p.2 z
  have hl := norm_sub_norm_le (J p.1 p.2 - J p.1 z) (p.2-z)
  refine (dist_triangle _ (J p.1 z) _).trans_lt ?_
  simp only [dist_eq_norm] at h₁ h₂ ⊢
  linarith

include h s in
theorem seam_inverse (ht : t ∈ S) :
    ContinuousAt (fun p : ℂ × ℂ => (J p.1).symm p.2) (t,z) := by
  let y := (J t).symm z
  have ha := ((h.analytic y).differentiableAt (h.domain.mem_nhds ht)).continuousAt
  have hb : ContinuousAt (fun p : ℂ × ℂ => J p.1 y) (t,z) := ha.comp_of_eq continuousAt_fst rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : ‖z - J t y‖ < ε/2 := by simpa [y] using half_pos hε
  filter_upwards [continuousAt_fst.eventually (h.domain.eventually_mem ht),
    (continuousAt_snd.sub hb).norm.eventually (eventually_lt_nhds h0)] with p hp he
  let a := (J p.1).symm p.2
  have hh := LocalDegree.close_secant (s.small _ hp) a y
  have hl := norm_sub_norm_le (a-y) (J p.1 a - J p.1 y)
  rw [norm_sub_rev (a-y)] at hl
  rw [show J p.1 a = p.2 from (J p.1).apply_symm_apply _] at hh hl
  change dist a y < ε
  rw [dist_eq_norm]
  change ‖p.2 - J p.1 y‖ < ε/2 at he
  linarith

include h s in
theorem seam_inside (ht : t ∈ S) (hz : z ∈ J t '' A) :
    uncurry Y =ᶠ[𝓝 (t,z)] uncurry (fun u => (quadraticMap u)^[m+1]) := by
  obtain ⟨U,hu,hi,he⟩ := s.overlap
  have hm : (J t).symm z ∈ U := by
    obtain ⟨a,ha,rfl⟩ := hz
    simpa using hi ha
  filter_upwards [continuousAt_fst.eventually (h.domain.eventually_mem ht),
    (seam_inverse (z:=z) h s ht).eventually (hu.eventually_mem hm)] with p hp hp'
  have h' := he p.1 hp _ hp'
  rw [Homeomorph.apply_symm_apply] at h'
  exact h'

include h s in
theorem seam_outside (ht : t ∈ S) (hz : z ∉ J t '' A) : InvertibleNear Y t z := by
  let a := (J t).symm z
  have ha : a ∈ Aᶜ := fun hh => hz ⟨a,hh,(J t).apply_symm_apply _⟩
  have hd : InvertibleNear (fun u y => (J u).symm y) t z := by
    refine ⟨fun u => J u,seam_inverse h s ht,
      .of_forall fun _ => Homeomorph.apply_symm_apply _ _,?_⟩
    filter_upwards [continuousAt_fst.eventually (h.domain.eventually_mem ht)] with p hp
    exact ⟨seam_forward h s hp,Homeomorph.symm_apply_apply _ _⟩
  obtain ⟨U,e⟩ := (h.patches _ s.center).extension
  have he : a ∉ J c '' A := by simpa [s.base] using ha
  apply (hd.comp (constant_inverse e.smooth (e.positive a he))).congr
  filter_upwards [continuousAt_fst.eventually (h.domain.eventually_mem ht),
    (seam_inverse (z:=z) h s ht).eventually (s.closed.isOpen_compl.eventually_mem ha)]
    with p hp hp'
  have h₁ := (h.patches _ hp).outside _ hp'
  have h₂ := (h.patches _ s.center).outside _ hp'
  rw [Homeomorph.apply_symm_apply] at h₁
  rw [s.base] at h₂
  exact h₁.trans h₂.symm

end Variation

end LeanLibrary.Tuning
