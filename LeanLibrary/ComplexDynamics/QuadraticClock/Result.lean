module

public import LeanLibrary.ComplexDynamics.QuadraticClock.Entry
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! QuadraticClock — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

/-- A common physical section, at every sufficiently large time. -/
theorem common_entry (h : Parametrization Qzero Z) {K : Set ℂ}
    (hc : IsCompact K) (hk : K ⊆ basin) : ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ K, 1 < (coord z + (n:ℂ)).re ∧
      (quadraticMap (1/4))^[n] z = start Z (coord z+n) := by
  obtain ⟨m,hm⟩ := hc.elim_directed_cover (sectionAt Z) (section_open h)
    (fun z hz => mem_iUnion.mpr (covered h (hk hz))) (monotone h).directed_le
  filter_upwards [eventually_ge_atTop m] with n hn z hz
  have hh := monotone h hn (hm hz)
  exact ⟨hh.2.1, section_value h hh⟩

theorem unique {Y : ℂ → ℂ} (h : Parametrization Qzero Z) (g : Parametrization Qzero Y)
    (hz : z ∈ target) : Z z = Y z := by
  have hi := identifies h hz
  obtain ⟨n,hn⟩ := common_entry g isCompact_singleton (singleton_subset_iff.mpr hi.1) |>.exists
  have he := (hn (start Z z) (mem_singleton _)).2
  rw [hi.2.1,iterates h hz] at he
  have hh (t : ℂ) (ht : t ∈ target) (m : ℕ) :
      Z (t+m) = Y (t+m) → Z t = Y t := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hw : t+m ∈ target := by
        change 1 ≤ (t+m).re
        rw [add_re,natCast_re]
        exact le_add_of_le_of_nonneg ht (Nat.cast_nonneg _)
      rw [Nat.cast_succ,← add_assoc,← h.add _ hw,← g.add _ hw]
      intro hu
      apply ih
      have hh' : 1+27/16*(Z (t+m)+Y (t+m)) ≠ 0 := by
        intro he'
        have ht' := congrArg norm (show (27/16:ℂ)*(Z (t+m)+Y (t+m)) = -1 by
          linear_combination he')
        rw [norm_mul,norm_neg,norm_one,show ‖(27/16:ℂ)‖ = 27/16 by norm_num] at ht'
        linarith [norm_add_le (Z (t+m)) (Y (t+m)),(h.small _ hw).2,(g.small _ hw).2]
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_right hh'
      unfold Qzero at hu
      linear_combination hu
  refine hh _ hz n ?_
  rw [start,start,affine_zero,affine_zero] at he
  exact mul_left_cancel₀ (by norm_num : (27/16:ℂ) ≠ 0) (add_right_cancel he)

end LeanLibrary.QuadraticClock
