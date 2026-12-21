module

public import LeanLibrary.ComplexDynamics.FlightSelection.Selection

/-! FlightSelection — Orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightSelection

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.MovingPhase LeanLibrary.TurnQuotient
variable {s z e : ℂ} {a b t : ℝ} {J : Set ℝ} {F : ℝ → ℂ → ℂ}

theorem left (hD : 0 < D) (hs : s ∈ disc D) (k : ℕ) :
    (k:ℝ) < ((k:ℂ)-s).re := by
  have hh := (Complex.re_le_norm _).trans (disc_iff.mp hs)
  rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at hh
  norm_num at hh
  rw [Complex.sub_re,Complex.natCast_re]
  linarith

theorem denom (hD : 0 < D) (hs : s ∈ disc D) (k : ℕ) : (k:ℂ)-s ≠ 0 := by
  have hh := left hD hs k
  intro he
  rw [he,Complex.zero_re] at hh
  exact (not_lt.mpr (Nat.cast_nonneg _)) hh

theorem rate (he : e = 1 ∨ e = -1) (hD : 0 < D) (hs : s ∈ disc D) (hk : 0 < k) :
    ‖detune e k s‖ < (k:ℝ)⁻¹ := by
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  rw [detune,norm_div,he',one_div]
  exact (inv_lt_inv₀ (norm_pos_iff.mpr (denom hD hs k)) (by positivity)).mpr
    ((left hD hs k).trans_le (Complex.re_le_norm _))

theorem orientation (hD : 0 < D) (hs : s ∈ disc D) (k : ℕ) :
    0 < (detune 1 k s).re ∧ (detune (-1) k s).re < 0 := by
  have hh := left hD hs k
  have hp : 0 < ((k:ℂ)-s)⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (denom hD hs k))
  simp only [detune,neg_div,one_div,Complex.neg_re]
  exact ⟨hp,neg_neg_of_pos hp⟩

theorem regular (hD : 0 < D) (hs : s ∈ disc D) (k : ℕ) (e : ℂ) :
    AnalyticAt ℂ (detune e k) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) (denom hD hs k)

theorem glue_offset (e s : ℂ) (k : ℕ) : detune e (k+1) (s+1) = detune e k s := by
  simp [detune]

end LeanLibrary.FlightSelection
