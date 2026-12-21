module

public import LeanLibrary.ComplexDynamics.TunedRayOffsets.Word

/-! TunedRayOffsets — Last. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayOffsets

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.SecondAccessCap

theorem reflection {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hne : x ≠ 1/2) :
    circleBit (conj (direction x)) = !(circleBit (direction x)) := by
  have he : conj (direction x) = direction (1-x) := by
    rw [direction,direction,← Complex.exp_conj]
    rw [show -((↑(1-x):ℂ))*(2*Real.pi*I) =
      conj (-(x:ℂ)*(2*Real.pi*I)) + -(2*Real.pi*I) by simp [map_ofNat];ring]
    rw [Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]
  rw [he,bit_value ⟨by linarith [hx.2],by linarith [hx.1]⟩,bit_value (Ioo_subset_Ico_self hx)]
  rcases hne.lt_or_gt with h|h
  · rw [decide_eq_true (by linarith : 1/2 ≤ 1-x),decide_eq_false h.not_ge]
    rfl
  rw [decide_eq_false (by linarith : ¬1/2 ≤ 1-x),decide_eq_true h.le]
  rfl

theorem last_pair (k : ℕ) (hu : u ∈ parameterAccess (plane (k+2) 0)) :
    circleBit (squareIter k u) ≠ circleBit (squareIter (k+1) u) ∧
    circleBit (squareIter k (conj u)) ≠ circleBit (squareIter (k+1) (conj u)) := by
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have he : 0 < (2:ℝ)^(k+2)-1 := by rw [pow_add];linarith
  let x := firstAngle (k+2)
  have ha : 0 < x := by unfold x firstAngle;positivity
  have hb : (2:ℝ)^k*x < 1/2 := by
    rw [show x = 1/(2^(k+2)-1) from rfl,← mul_div_assoc,div_lt_div_iff₀ he (by norm_num),
      pow_add];linarith
  have hc : 1/2 < (2:ℝ)^(k+1)*x := by
    rw [show x = 1/(2^(k+2)-1) from rfl,← mul_div_assoc,div_lt_div_iff₀ (by norm_num) he,
      pow_add,pow_add];linarith
  have hd : (2:ℝ)^(k+1)*x < 1 := by rw [pow_succ];linarith
  have hh : x < 1/2 := (le_mul_of_one_le_left ha.le h).trans_lt hb
  have hx (a : ℝ) (ha : 0 < a) (hb : a < 1/2) :
      circleBit (direction a) = false ∧ circleBit (conj (direction a)) = true := by
    rw [reflection ⟨ha,by linarith⟩ hb.ne,bit_value ⟨ha.le,by linarith⟩,
      decide_eq_false hb.not_ge]
    exact ⟨rfl,rfl⟩
  have hy : circleBit (direction (2^(k+1)*x)) = true ∧
      circleBit (conj (direction (2^(k+1)*x))) = false := by
    rw [reflection ⟨by positivity,hd⟩ hc.ne',bit_value ⟨by positivity,hd⟩,decide_eq_true hc.le]
    exact ⟨rfl,rfl⟩
  have eq (z : ℂ) (i : ℕ) : squareIter i (conj z) = conj (squareIter i z) := by
    simp [squareIter]
  rw [eq,eq]
  rw [root_access (TruncatedWake.primary (by omega))] at hu
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  change u = direction x ∨ u = direction (2*x) at hu
  rcases hu with rfl|rfl
  · have hg := hx _ (by positivity) hb
    simp only [← angle_power,angleAfter,hg.1,hg.2,hy.1,hy.2]
    decide
  have h₁ : squareIter k (direction (2*x)) = direction (2^(k+1)*x) := by
    rw [← angle_power,angleAfter,pow_succ,mul_assoc]
  have h₂ : squareIter (k+1) (direction (2*x)) = direction x := by
    have hu := (RayClock.exact_sides (by omega : 1 < k+2) (mem_insert _ _)).1.2
    rw [← angle_power,angleAfter,pow_succ,mul_assoc] at hu
    rwa [← angle_power,angleAfter]
  rw [h₁,h₂,hy.1,hy.2,(hx x ha hh).1,(hx x ha hh).2]
  decide

end LeanLibrary.TunedRayOffsets
