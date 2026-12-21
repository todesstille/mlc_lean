module

public import LeanLibrary.ComplexDynamics.FullCopyMarks.Radius

/-! FullCopyMarks — Root. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullCopyMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

def turnLog (θ : ℚ) : ℂ := 2*(Real.pi:ℂ)*I*θ

theorem turnLog_norm (θ : ℚ) : ‖turnLog θ‖ = 2*Real.pi*|(θ:ℝ)| := by
  simp [turnLog,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    ← Complex.ofReal_ratCast]
  rw [← Real.norm_eq_abs,Rat.norm_cast_real]

theorem unit_turn {α : ℚ} (ha : α.num = 1 ∨ α.num = -1) :
    ‖turnLog α‖ = 2*Real.pi/(α.den:ℝ) ∧ ‖turnLog α‖ ≤ 7/(α.den:ℝ) := by
  have he : |(α:ℝ)| = 1/(α.den:ℝ) := by
    rw [Rat.cast_def,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (α.den:ℝ) by positivity)]
    rcases ha with ha|ha <;> simp [ha]
  rw [turnLog_norm,he,← mul_div_assoc,mul_one]
  exact ⟨rfl,div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)⟩

/-- This covers the cut itself, where either sign of half a turn
has the same distance. -/
theorem nearest_exp {w : ℂ} (hw : ‖w‖ ≤ Real.pi) : ‖log (exp w)‖ = ‖w‖ := by
  have hr : (log (exp w)).re = w.re := by rw [log_re,norm_exp,Real.log_exp]
  have hi : |(log (exp w)).im| = |w.im| := by
    rw [log_im,← Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi (exp w)), Real.cos_abs,
      cos_arg (exp_ne_zero _), exp_re,norm_exp,mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
      ← Real.cos_abs w.im,Real.arccos_cos (abs_nonneg _) ((abs_im_le_norm _).trans hw)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply,hr,
    ← sq ((log (exp w)).im),← sq w.im,← sq_abs (log (exp w)).im,hi,sq_abs]

theorem top_radius (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) (hθ : |(θ i:ℝ)| ≤ 1/2) :
    2*Real.pi*|(θ i:ℝ)| ≤ radius S i i := by
  have he : levelMultiplier S i (r i) = exp (turnLog (θ i)) := (S i).data.angle
  have hu := point_le h le_rfl (copy_mem S i)
  have ht : ‖turnLog (θ i)‖ ≤ Real.pi := by
    rw [turnLog_norm]; nlinarith [Real.pi_pos]
  rwa [he,nearest_exp ht,turnLog_norm] at hu

theorem unit_top (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) (ha : (θ i).num = 1 ∨ (θ i).num = -1) :
    2*Real.pi/((θ i).den:ℝ) ≤ radius S i i := by
  have he : levelMultiplier S i (r i) = exp (turnLog (θ i)) := (S i).data.angle
  have hu := point_le h le_rfl (copy_mem S i)
  have ht : ‖turnLog (θ i)‖ ≤ Real.pi := by
    have hh : (2:ℝ) ≤ (θ i).den := by exact_mod_cast h.large i
    rw [(unit_turn ha).1,div_le_iff₀ (by linarith : 0 < ((θ i).den:ℝ))]
    nlinarith [Real.pi_pos]
  rwa [he,nearest_exp ht,(unit_turn ha).1] at hu

end LeanLibrary.FullCopyMarks
