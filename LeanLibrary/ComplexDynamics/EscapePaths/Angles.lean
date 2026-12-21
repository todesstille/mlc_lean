module

public import LeanLibrary.ComplexDynamics.EscapePaths.Result

/-! Address-level consequences. No component, sector or chart is supplied
by the caller. Index zero denotes the first satellite attachment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.SatelliteShrinking
open LeanLibrary.TowerCriticalVisits LeanLibrary.CompactSides

def signedAngle (q : ℕ → ℕ) (positive : ℕ → Bool) (n : ℕ) : ℚ :=
  if positive n then (q n : ℚ)⁻¹ else -(q n : ℚ)⁻¹

theorem signed_den {q : ℕ → ℕ} (hq : ∀ i, 1 < q i) (positive : ℕ → Bool) (i : ℕ) :
    (signedAngle q positive i).den = q i := by
  have hn : (q i : ℚ) ≠ 0 := by exact_mod_cast (show q i ≠ 0 by have := hq i; omega)
  unfold signedAngle
  split <;> simp only [Rat.neg_den,Rat.den_inv_of_ne_zero hn,Rat.num_natCast,Int.natAbs_natCast]

def signedPlane (q : ℕ → ℕ) (positive : ℕ → Bool) (hq : ∀ i, 1 < q i) : Plane :=
  fromAngles (signedAngle q positive) (fun i => (signed_den hq positive i).symm ▸ hq i)

theorem signed_tail {q : ℕ → ℕ} (hq : ∀ i, 1 < q i) (positive : ℕ → Bool) (b : ℕ) :
    UnitTail ((signedPlane q positive hq).drop b) := by
  intro n i _
  rw [Plane.angle_drop]
  have hi := Rat.inv_natCast_num_of_pos (lt_trans zero_lt_one (hq (b+i)))
  change (signedAngle q positive (b+i)).num = 1 ∨ (signedAngle q positive (b+i)).num = -1
  unfold signedAngle
  split <;> simp [hi]

/-- The main theorem with independent signs and an eventually nondecreasing
sequence of denominators. Conclusion includes arbitrary preliminary tuning. -/
theorem signed_copies (q : ℕ → ℕ) (positive : ℕ → Bool) (hq : ∀ i, 1 < q i)
    (hg : Tendsto q atTop atTop) (hm : ∀ᶠ i in atTop, q i ≤ q (i+1)) :
    Conclusion (signedPlane q positive hq) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hm
  obtain ⟨_,_,ht⟩ := first_paper
  apply (ht _ _ (signed_tail hq positive b)).2.1
  all_goals
    have he : ((signedPlane q positive hq).drop b).q = fun i => (q (i+b) : ℝ) := by
      funext i
      rw [Plane.q_drop]
      change ((signedAngle q positive (b+i)).den:ℝ) = _
      rw [signed_den hq,Nat.add_comm b i]
  · unfold Grows
    rw [he]
    exact (tendsto_add_atTop_iff_nat b).mpr ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hg)
  rw [he]
  apply monotone_nat_of_le_succ
  intro i
  rw [Nat.add_right_comm i 1 b]
  exact_mod_cast hb (i+b) (Nat.le_add_left _ _)

/-- In particular the linear sequence Q, Q+1, ... works from any Q ≥ 2. -/
theorem linear_copies (Q : ℕ) (hQ : 2 ≤ Q) (positive : ℕ → Bool) :
    Conclusion (signedPlane (fun i => Q+i) positive (fun _ => by omega)) := by
  apply signed_copies
  · exact tendsto_atTop_mono (fun n => Nat.le_add_left n Q) tendsto_id
  exact Eventually.of_forall fun _ => by omega


/-- The example 1/3, 1/4, ... from the introduction, without hypotheses. -/
theorem example_one_third :
    let S := (signedPlane (fun i => 3+i) (fun _ => true) (fun _ => by omega)).sectors
    Tendsto (fun n => diam (levelLocus S n)) atTop (𝓝 0) ∧
      ∃ c, (⋂ n, levelLocus S n) = {c} ∧ ConnectedAtPoint mandelbrotSet c := by
  have hh := linear_copies 3 (by decide) (fun _ => true)
  exact ⟨hh.1,hh.2.1⟩

end LeanLibrary.EscapePaths
