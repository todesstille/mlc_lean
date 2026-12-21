module

public import LeanLibrary.ComplexDynamics.ZeroRayTurns.Result

/-! Part I §4. Continuous argument and actual turns at arbitrary real times. -/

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

/-- A continuous logarithm over a real line, normalized at the origin. -/
theorem logarithm (hc : Continuous F) (hn : ∀ X, F X ≠ 0) :
    ∃ B : ℝ → ℂ, Continuous B ∧ (∀ X, exp (B X) = F X) ∧ B 0 = log (F 0) := by
  have hs : IsSimplyConnected (univ : Set ℝ) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace ⟨0,mem_univ _⟩
    change SimplyConnectedSpace (univ : Set ℝ)
    infer_instance
  have hh : (0:ℂ) ∉ F '' univ := by rintro ⟨x,_,he⟩; exact hn x he
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ hc.continuousOn hh
  have ha := continuousOn_univ.mp hf
  have hi : ∀ x, exp (f x) = F x := fun x => he (mem_univ x)
  refine ⟨fun x => f x-f 0+log (F 0),by fun_prop,fun x => ?_,by simp⟩
  rw [exp_add,exp_sub,hi,hi,exp_log (hn _),div_mul_cancel₀ _ (hn _)]

def imageRay (a : ℂ) (G : ℂ → ℂ) (X : ℝ) := disk a (ray G X)

theorem no_pole (h : Data a G σ b C t) (X : ℝ) : ray G X - conj a ≠ 0 := by
  have hi := (zero_ray_fourth h.mem h.win.shape.up h.series _ (scale_pos X)).2
  exact norm_pos_iff.mp (h.win.shape.pos.trans_le (sep h.win.shape hi))

theorem omit_fixed {a c u : ℂ} (h : ExternalSeries c G) (hf : quadraticMap c a = a)
    (hu : ‖u‖ = 1) (hs : 0 < s) : dynRay G u s ≠ a := by
  have hi := ray_arg hu hs
  have hj := ray_arg (u := squareIter 1 u) (by simp [squareIter,hu]) (show 0 < 2^1*s by positivity)
  have he := (ray_potential h hi.1 hi.2).2
  have hm := (ray_potential h hj.1 hj.2).2
  rw [← ray_iterate h hu hs 1,Function.iterate_one] at hm
  intro ha
  rw [ha,hf] at hm
  rw [ha] at he
  linarith

theorem nz (h : Data a G σ b C t) (X : ℝ) : imageRay a G X ≠ 0 := by
  have hf : quadraticMap (param a) a = a := by unfold quadraticMap param; ring
  exact div_ne_zero (sub_ne_zero.mpr (omit_fixed h.series hf norm_one (scale_pos X))) (no_pole h X)

theorem continuous_image (h : Data a G σ b C t) : Continuous (imageRay a G) := by
  have hr := continuous_ray h.series
  exact (hr.sub continuous_const).div (hr.sub continuous_const) (no_pole h)

end LeanLibrary.ContinuousZeroTurns
