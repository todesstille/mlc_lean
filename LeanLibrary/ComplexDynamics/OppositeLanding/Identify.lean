module

public import LeanLibrary.ComplexDynamics.SheetEnds.Result
public import LeanLibrary.ComplexDynamics.FirstPhaseDisks.Result

/-! Identify the opposite free disk from zero-ray motion. -/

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

theorem scale_limit : Tendsto scale atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ) < 2))))).const_mul 16
  rw [mul_zero] at he
  exact ⟨he,Eventually.of_forall scale_pos⟩

theorem face_one (α : ℚ) : face α 1 = 1 := by unfold face;split <;> simp

theorem late_inside (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet)
    (hx : 0 ≤ X) (hl : L * (-(beta α z).im) ≤ 1/2)
    (hk : time (1/5) speed L + 1 ≤ X * (-(beta α z).im)) :
    ray (seriesAt c) X ∈ OrientedRayDisk.inside α z L := by
  rw [OrientedRayDisk.inside,mem_preimage,ray,face_ray hc (norm_one (α := ℂ)) α (scale_pos X),
    face_one,← h.parameter]
  exact late h.actual hx hl hk

theorem identify (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet) :
    betaPoint c = 1-z := by
  have hp := h.actual.win.shape.pos
  have hs := h.actual.win.shape.small
  have hh : ∀ᶠ X : ℝ in atTop, (face α (ray (seriesAt c) X)).im < 0 := by
    filter_upwards [eventually_ge_atTop (0:ℝ),(tendsto_id.atTop_mul_const hp).eventually
      (eventually_ge_atTop (time (1/5) speed 1+1))] with X hx hv
    exact (late_inside h hc hx (show 1*(-(beta α z).im) ≤ 1/2 by linarith) hv).1
  obtain ⟨hl,hf⟩ := beta_lands hc
  have ht : Tendsto (ray (seriesAt c)) atTop (𝓝 (betaPoint c)) := Tendsto.comp hl scale_limit
  have hi := le_of_tendsto
    (continuous_im.continuousAt.tendsto.comp ((face_continuous α).continuousAt.tendsto.comp ht))
    (hh.mono fun _ hx => hx.le)
  have he : c = param (1-z) := by
    apply (face_involutive α).injective
    rw [← face_param]
    exact h.parameter.symm
  have he' : (betaPoint c-(1-z)) * (betaPoint c-z) = 0 := by
    unfold quadraticMap at hf
    unfold param at he
    linear_combination hf - he
  rcases mul_eq_zero.mp he' with h₁|h₂
  · exact sub_eq_zero.mp h₁
  · change (face α (betaPoint c)).im ≤ 0 at hi
    rw [sub_eq_zero.mp h₂,OrientedRayDisk.flip,sub_im,one_im] at hi
    linarith

end LeanLibrary.OppositeLanding
