module

public import LeanLibrary.ComplexDynamics.OppositeLanding.Pocket

/-! OppositeLanding — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OppositeLanding

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks
open LeanLibrary.QuadrantMotion LeanLibrary.QuadrantDisks
open LeanLibrary.BackwardProgress LeanLibrary.ZeroRayTurns LeanLibrary.FirstPhaseGeometry
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseDisks
variable {α : ℚ} {a c w u z β : ℂ} {P Q L X σ : ℝ} {G : ℂ → ℂ}

/-- Use a holomorphic coordinate in the original plane for either
sign. Reflection will only be needed to estimate the ray motion. -/
def undo (a w : ℂ) := (a-w*conj a)/(1-w)

theorem right_inverse (hn : a ≠ conj a) (hw : ‖w‖ < 1) :
    undo a w ≠ conj a ∧ disk a (undo a w) = w := by
  have he : 1-w ≠ 0 := sub_ne_zero.mpr fun h => hw.ne (by rw [← h,norm_one])
  have hs : undo a w ≠ conj a := by
    intro h
    rw [undo,div_eq_iff he] at h
    exact hn (by linear_combination h)
  refine ⟨hs,?_⟩
  rw [disk,div_eq_iff (sub_ne_zero.mpr hs),undo]
  field_simp
  ring

theorem left_inverse (hn : a ≠ conj a) (hw : w ≠ conj a) : undo a (disk a w) = w := by
  have hs : 1 - disk a w ≠ 0 := by
    intro he
    rw [disk,sub_eq_zero,eq_div_iff (sub_ne_zero.mpr hw)] at he
    exact hn (by linear_combination he)
  rw [undo,div_eq_iff hs,disk]
  field_simp
  ring

theorem no_equal (h : Geometry (beta α z) (face α c) P Q) : 1-z ≠ conj (1-z) := by
  intro he
  have hi := congrArg Complex.im he
  rw [conj_im] at hi
  have hp := h.actual.win.shape.pos
  unfold beta face at hp
  split at hp
  · linarith
  · rw [conj_im] at hp;linarith

theorem reflected (α : ℚ) (a w : ℂ) :
    disk (face α a) (face α w) = face α (disk a w) := by
  unfold face disk
  split <;> simp [map_div₀]

theorem norm_face (α : ℚ) (a : ℂ) : ‖face α a‖ = ‖a‖ := by
  unfold face;split <;> simp

theorem in_region (h : Shape a σ) (hw : ‖disk a w‖ < 1-L*σ) (hn : w ≠ conj a)
    (hl : 0 < L) : w ∈ region a σ L := by
  refine ⟨?_,by unfold depth;linarith⟩
  have he : ‖disk a w‖ < 1 := hw.trans (sub_lt_self _ (mul_pos hl h.pos))
  rw [disk,norm_div,div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))] at he
  by_contra! h'
  nlinarith [QuadrantMotion.square (z := w) h,h.pos,norm_nonneg (w-a)]

def size (α : ℚ) (z : ℂ) := 1-deep*(-(beta α z).im)
def source (α : ℚ) (z : ℂ) := ball (0:ℂ) (size α z)

theorem small (h : Geometry (beta α z) (face α c) P Q) (hw : w ∈ source α z) :
    ‖w‖ < 1 :=
  (mem_ball_zero_iff.mp hw).trans (sub_lt_self _ (mul_pos deep_pos h.actual.win.shape.pos))

theorem enters (h : Geometry (beta α z) (face α c) P Q) :
    MapsTo (fun v => -undo (1-z) v) (source α z) (pocket α z) := by
  intro v hv
  obtain ⟨hn,he⟩ := right_inverse (no_equal h) (small h hv)
  rw [pocket,mem_ofPred_eq,neg_neg,OrientedRayDisk.inside,mem_preimage]
  apply in_region h.actual.win.shape _ _ deep_pos
  · rw [beta,reflected,he,norm_face]
    exact mem_ball_zero_iff.mp hv
  · rw [beta,show conj (face α (1-z)) = face α (conj (1-z)) by unfold face;split <;> rfl]
    exact (face_involutive α).injective.ne hn

theorem undo_analytic (h : Geometry (beta α z) (face α c) P Q) :
    AnalyticOnNhd ℂ (fun v => -undo (1-z) v) (source α z) := by
  intro v hv
  have hh := small h hv
  have hn : 1-v ≠ 0 := sub_ne_zero.mpr fun e => hh.ne (by rw [← e,norm_one])
  exact ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).div
    (analyticAt_const.sub analyticAt_id) hn).neg

theorem undo_injective (h : Geometry (beta α z) (face α c) P Q) :
    InjOn (fun v => -undo (1-z) v) (source α z) := by
  intro v hv w hw he
  have hi := congrArg (disk (1-z)) (neg_injective he)
  rwa [(right_inverse (no_equal h) (small h hv)).2,
    (right_inverse (no_equal h) (small h hw)).2] at hi

end LeanLibrary.OppositeLanding
