module

public import LeanLibrary.ComplexDynamics.ContinuousZeroTurns.Line

/-! ContinuousZeroTurns — Branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ContinuousZeroTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

structure LogRay (a : ℂ) (G : ℂ → ℂ) (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  eq : ∀ X, exp (F X) = imageRay a G X
  zero : F 0 = log (imageRay a G 0)

theorem exists_log (h : Data a G σ b C t) : ∃ F, LogRay a G F := by
  obtain ⟨F,hF,he,h₀⟩ := logarithm (continuous_image h) (nz h)
  exact ⟨F,hF,he,h₀⟩

theorem principal {S : Set ℝ} (hc : ContinuousOn F S) (hs : IsPreconnected S)
    (hz : 0 ∈ S) (hl : ∀ X ∈ S, exp (F X) ∈ slitPlane)
    (hf : F 0 = log (exp (F 0))) : ∀ X ∈ S, F X = log (exp (F X)) := by
  have he := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hc
    ((hc.cexp).clog hl)
    (fun x _ => Subtype.ext (exp_log (exp_ne_zero (F x))).symm) hz hf
  exact fun _ hx => he hx

theorem initial_arg (h : Data a G σ b C t) (r : LogRay a G F)
    (hx : 0 ≤ X) (hl : X ≤ 1) : |(F X).im| ≤ 4*σ := by
  have hi (Y) (hy : Y ∈ Icc (0:ℝ) 1) : ‖exp (F Y)-1‖ ≤ σ := by
    rw [r.eq,norm_sub_rev]; exact initial h hy.1 hy.2
  have he : F X = log (exp (F X)) := by
    refine principal r.cont.continuousOn isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
      ?_ (by rw [r.eq];exact r.zero) X ⟨hx,hl⟩
    intro Y hy
    have hh := abs_le.mp ((abs_re_le_norm _).trans (hi Y hy))
    rw [sub_re,one_re] at hh
    exact mem_slitPlane_iff.mpr (.inl (by linarith [hh.1,h.fine]))
  have hh := hi X ⟨hx,hl⟩
  rw [he,log_im]
  exact (near_angle (hh.trans (by linarith [h.fine]))).trans (by linarith)

theorem step_exp (h : Data a G σ b C t) (r : LogRay a G F) (hx : 0 ≤ X) :
    exp (F X - F (X+1)) = factor a (ray G (X+1)) := by
  have he : step a (ray G (X+1)) = ray G X := by
    rw [ray,ray,shift]; exact half_step h.series (scale_pos _)
  have hw := point h hx
  rw [← he] at hw
  have hu := relation h.win.shape (point h (by linarith : 0 ≤ X+1)) hw
  rw [he] at hu
  rw [exp_sub,r.eq,r.eq]
  exact (div_eq_iff (nz h _)).mpr (by rw [mul_comm];exact hu)

theorem continuous_step (h : Data a G σ b C t) (r : LogRay a G F)
    (hx : 0 ≤ X) : F X - F (X+1) = log (factor a (ray G (X+1))) := by
  let D := fun Y => F Y-F (Y+1)
  have hc : Continuous D := r.cont.sub (r.cont.comp (continuous_id.add continuous_const))
  have hz : D 0 = log (exp (D 0)) := by
    have hh := abs_le.mp (initial_arg h r (X := 1) zero_le_one le_rfl)
    have hi := abs_le.mp (initial_arg h r (X := 0) le_rfl zero_le_one)
    have he : (D 0).im = (F 0).im-(F 1).im := by simp [D]
    symm
    apply log_exp <;> linarith [h.fine,Real.pi_gt_three,hi.1,hi.2,hh.1,hh.2]
  rw [← step_exp h r hx]
  refine principal hc.continuousOn isPreconnected_Ici (mem_Ici.mpr le_rfl) ?_ hz X hx
  intro Y hy
  have hw := point h (show 0 ≤ Y from hy)
  have he : step a (ray G (Y+1)) = ray G Y := by
    rw [ray,ray,shift]; exact half_step h.series (scale_pos _)
  rw [← he] at hw
  have hm := (control h.win (point h (show 0 ≤ Y+1 from by linarith [show 0 ≤ Y from hy])) hw).close
  have hh := abs_le.mp ((abs_re_le_norm _).trans hm)
  rw [sub_re,one_re] at hh
  unfold D
  rw [step_exp h r hy]
  exact mem_slitPlane_iff.mpr (.inl (by linarith [hh.1,h.fine]))

end LeanLibrary.ContinuousZeroTurns
