module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Access

/-! RepellingAccess — Lobe. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

variable (P : Access) {s : ℝ}

def Access.cut := ‖P.a‖ / P.r

def Access.lobe (s : ℝ) := {z : ℂ | s < (P.a / z).re}

theorem Access.cut_pos : 0 < P.cut := div_pos (norm_pos_iff.mpr P.ne) P.pos

theorem Access.punctured (hs : P.cut ≤ s) (hz : z ∈ P.lobe s) : z ≠ 0 := by
  rintro rfl
  have hh : 0 < (P.a / 0).re := (P.cut_pos.trans_le hs).trans hz
  simp at hh

theorem Access.open_lobe (hs : P.cut ≤ s) : IsOpen (P.lobe s) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h : ContinuousAt (fun z => (P.a / z).re) z :=
    continuous_re.continuousAt.comp (continuousAt_const.div continuousAt_id (P.punctured hs hz))
  exact h.eventually (lt_mem_nhds (show s < (P.a/z).re from hz))

theorem Access.nonempty (s : ℝ) : (P.lobe s).Nonempty := by
  refine ⟨P.a / (↑s + 1), ?_⟩
  change s < (P.a / (P.a / (↑s + 1))).re
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ P.ne, add_re,ofReal_re,one_re]
  exact lt_add_one _

theorem Access.in_disk (hs : P.cut ≤ s) : P.lobe s ⊆ ball 0 P.r := by
  intro z hz
  have h : ‖P.a‖ / P.r < ‖P.a / z‖ :=
    (lt_of_le_of_lt hs (show s < (P.a/z).re from hz)).trans_le (re_le_norm _)
  rw [norm_div] at h
  exact mem_ball_zero_iff.mpr (lt_of_not_ge fun hn =>
    (not_lt_of_ge (div_le_div_of_nonneg_left (norm_nonneg _) P.pos hn)) h)

theorem Access.advance (hs : P.cut ≤ s) (hz : z ∈ P.lobe s) : P.f z ∈ P.lobe (s+1/2) :=
  lt_trans (add_lt_add_left (show s < (P.a/z).re from hz) _)
    (P.reverse _ (P.in_disk hs hz) (P.punctured hs hz))

theorem Access.invariant (hs : P.cut ≤ s) : MapsTo P.f (P.lobe s) (P.lobe s) :=
  fun _ hz => lt_trans (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/2)) (P.advance hs hz)

end LeanLibrary.RepellingAccess
