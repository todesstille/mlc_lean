module

public import LeanLibrary.ComplexDynamics.LiftPassage.Obstruction

/-! Forward continuation throughout the long strip, uniformly at all heights. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {v : ℂ}

structure Passage (h : ℂ → ℂ) (a : ℂ) (D R ρ : ℝ) (W : ℂ → ℂ) : Prop where
  control : Control h a R ρ W
  range : Range a R D
  lift : IsLift h a (theta a D)
  shift : ∀ w ∈ theta a D, ‖error (liftMap h a) w‖ ≤ 1/4

def path (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (z : ℂ) (n : ℕ) :=
  (liftMap h a)^[n] (W z)

theorem path_step (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    path h a W z (n+1) = liftMap h a (path h a W z n) := iterate_succ_apply' _ _ _

theorem interior_safe (b : Range a R D) (hc : corridor a v)
    (hl : 2*D ≤ ‖v‖) (hr : 2*D ≤ ‖v-a⁻¹‖) : v ∈ theta a D := by
  have he (k : ℤ) : 2*D ≤ ‖v-(k:ℂ)/a‖ := by
    by_cases h₀ : k = 0
    · simpa [h₀]
    by_cases h₁ : k = 1
    · simpa [h₁]
    have hu := mul_le_mul_of_nonneg_left (hc k h₀ h₁) (norm_nonneg a⁻¹)
    rw [show ‖a⁻¹‖*(32*‖a‖*‖v-(k:ℂ)/a‖) = 32*(‖a⁻¹‖*‖a‖)*‖v-(k:ℂ)/a‖ by ring,
      norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr b.sector.1),← norm_inv] at hu
    linarith [b.offset,b.width,b.large,abs_re_le_norm a⁻¹,le_abs_self a⁻¹.re]
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds v (by linarith [b.large] : 0 < D)) ?_
  intro w hw hh
  obtain ⟨k,hk⟩ := mem_iUnion.mp hh
  have ht := he k
  rw [← dist_eq_norm] at ht
  have hu := mem_ball.mp hw
  rw [dist_comm] at hu
  linarith [dist_triangle v w ((k:ℂ)/a),mem_ball.mp hk]

theorem Passage.chain (p : Passage h a D R ρ W) (hz : z ∈ strip)
    (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) :
    Chain h a W z (path h a W z) n ∧ Safe a (path h a W z n) ∧
    path h a W z n ∈ theta a D ∧ 2*D ≤ ‖path h a W z n-a⁻¹‖ := by
  have hb := p.range
  have hm := p.control
  have aux {j : ℕ} (hj : (j:ℝ)+reserve R D ≤ a⁻¹.re) (c : Chain h a W z (path h a W z) j)
      (hv : 1 ≤ ‖path h a W z j-a⁻¹‖) :
      Chain h a W z (path h a W z) j ∧ Safe a (path h a W z j) ∧
        path h a W z j ∈ theta a D ∧ 2*D ≤ ‖path h a W z j-a⁻¹‖ := by
    obtain ⟨hr,hr'⟩ := ahead hm c hb hj hv
    obtain ⟨hl,hl'⟩ := (rough hm c).origin hb
    have hc := (rough hm c).free hb (by linarith [reserve_pos R D])
    exact ⟨c,⟨hc,by linarith [hb.size,hb.large],by linarith [hb.size,hb.large],hl',hr'⟩,
      interior_safe hb hc hl hr,hr⟩
  induction n with
  | zero =>
    apply aux hn ⟨hz,rfl,by simp,by simp,by simp⟩
    change 1 ≤ ‖W z-a⁻¹‖
    rw [norm_sub_rev]
    linarith [(period_clear hm hz).1,hb.real,le_abs_self a⁻¹.re,abs_re_le_norm a⁻¹]
  | succ n ih =>
    push_cast at hn
    obtain ⟨c,hs,ht,hd⟩ := ih (by linarith)
    have he := p.shift _ ht
    apply aux (by push_cast; exact hn)
    · refine ⟨hz,rfl,fun _ _ => path_step _ _ _ _ _,?_,?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact c.safe i hi
        · exact hs
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact c.shift i hi
        · exact he
    · let v := path h a W z n
      have hy : ‖liftMap h a v - v‖ ≤ 2 := by
        have hx := norm_sub_norm_le (liftMap h a v - v) 1
        rw [norm_one,sub_sub] at hx
        change ‖liftMap h a v-(v+1)‖ ≤ 1/4 at he
        linarith
      rw [path_step]
      have hx := norm_sub_le_norm_sub_add_norm_sub v (liftMap h a v) a⁻¹
      rw [norm_sub_rev v (liftMap h a v)] at hx
      change 2*D ≤ ‖v-a⁻¹‖ at hd
      change 1 ≤ ‖liftMap h a v-a⁻¹‖
      linarith [hb.large]

end LeanLibrary.LiftPassage
