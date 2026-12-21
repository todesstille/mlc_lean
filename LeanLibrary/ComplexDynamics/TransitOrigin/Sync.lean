module

public import LeanLibrary.ComplexDynamics.TransitOrigin.Exit

/-! TransitOrigin — Sync. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitOrigin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

theorem real_raw (hl : (L : Filter ℕ) ≤ atTop) (m : ℕ) :
    raw L m base = -((exitValue L m)⁻¹ : ℝ) := by
  have he : ((clock L m base).re:ℂ) = clock L m base := by
    exact Complex.ext (ofReal_re _) (by simp [symmetry_offset hl on_real_line m])
  rw [raw,reciprocal,quadratic_coeff,exitValue]
  push_cast
  rw [he]

theorem slow_end (hl : (L : Filter ℕ) ≤ atTop) :
    Tendsto (exitValue L) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (exitValue L n)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1)
      (tendsto_natCast_atTop_atTop.atTop_div_const (show (0:ℝ) < 2 by norm_num)))
    filter_upwards [growth hl base] with n hn
    have hh := hn.2.trans (norm_sub_le _ _)
    rw [real_raw hl,norm_neg,norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (exit_pos hl n)),norm_one] at hh
    linarith
  simpa [comp_def] using tendsto_inv_atTop_zero.comp ht

theorem synchronized (hl : (L : Filter ℕ) ≤ atTop) (hm : (M : Filter ℕ) ≤ atTop) :
    Tendsto (fun m => raw L m base - raw M m base) atTop (𝓝 0) := by
  have ht := ((slow_end hl).add (slow_end hm)).const_mul 8
  rw [zero_add,mul_zero] at ht
  apply squeeze_zero_norm (a := fun n => 8*(exitValue L n+exitValue M n)) _ ht
  intro n
  rw [real_raw hl,real_raw hm,← neg_sub_neg,neg_neg,neg_neg,norm_sub_rev,← ofReal_sub,
    norm_real,Real.norm_eq_abs]
  exact common_time hl hm (exit_limit hl n) (exit_pos hl n) (exit_limit hm n) (exit_pos hm n)

end LeanLibrary.TransitOrigin
