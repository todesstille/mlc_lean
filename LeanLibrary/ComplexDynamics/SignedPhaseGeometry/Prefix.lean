module

public import LeanLibrary.ComplexDynamics.FirstPhaseGeometry.Result

/-! Part I §4. From a two-level start to the fixed point geometry with either sign. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedPhaseGeometry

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


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

/-- Only the first two angles are constrained. -/
theorem initial_error (hb : Start 1) :
    ∃ Q : ℝ, FirstPhaseGeometry.threshold ≤ Q ∧
    ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ},
      FromMain θ (H,r) → Signed θ 1 → High Q θ 1 →
      ∀ T : ∀ i, LevelSector (chainPeriod θ) H θ r i,
        ∀ j ≥ 1, ∀ c ∈ levelLocus T j,
        ‖log (levelMultiplier T 0 c)-turnLog (θ 0)‖ ≤
          32/((θ 1).den:ℝ)/((θ 0).den:ℝ)^2 := by
  obtain ⟨Q,R,E,t,_,_,_,ht,_,h₁⟩ := ReadingPhysicalMarks.uniform
  obtain ⟨D,B,_,hs⟩ := hb
  let V := max FirstPhaseGeometry.threshold (max Q (max D (8/t)))
  refine ⟨V,le_max_left ..,?_⟩
  intro θ H r h hu hq T j hj c hc
  have h₂ (i) (hi : i ≤ 1) := (le_max_right ..).trans_lt (hq i hi)
  have h₃ (i) (hi : i ≤ 1) := (le_max_right ..).trans_lt (h₂ i hi)
  obtain ⟨s,e⟩ := h₁ h hu (fun i hi => (le_max_left ..).trans_lt (h₂ i hi)) T
  have hh := (hs h hu (fun i hi => (le_max_left ..).trans_lt (h₃ i hi)) T 1 le_rfl).1
  have hp : (0:ℝ) < (θ 1).den := by exact_mod_cast (θ 1).den_pos
  have hd : FullCopyMarks.radius T 1 1 ≤ t := by
    refine hh.le.trans ((div_le_iff₀ hp).mpr ?_)
    rw [mul_comm]
    exact ((div_lt_iff₀ ht).mp ((le_max_right ..).trans_lt (h₃ 1 le_rfl))).le
  have he := level_nesting h.2 T hj hc
  have hp' := (point_le h.2 (le_rfl : 1 ≤ 1) he).trans hh.le
  refine (e.previous 0 1 le_rfl le_rfl hd c he).2.2.2.trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [show (32:ℝ)=4*8 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hp' (by norm_num)

theorem marked (h : FromMain θ (H,r)) (hc : c ∈ levelLocus T j) :
    param (1-(T 0).f c) = c ∧ exp (log (levelMultiplier T 0 c)) = 2*(T 0).f c ∧
    c ∈ mandelbrotSet := by
  have hm := (T 0).data.branch.exactPeriod c (copy_branch h.2 (Nat.zero_le j) hc)
  rw [chainPeriod] at hm
  have hf : quadraticMap c ((T 0).f c) = (T 0).f c := by
    have := iterate_minimalPeriod (f := quadraticMap c) (x := (T 0).f c)
    rwa [hm,iterate_one] at this
  refine ⟨?_,?_,?_⟩
  · unfold param
    unfold quadraticMap at hf
    linear_combination -hf
  · rw [exp_log (multiplier_ne h.2 (Nat.zero_le j) hc),levelMultiplier,
      chainPeriod,iterate_one,deriv_quadraticMap]
  exact ((T j).data.portrait c (copy_inside T j hc)).landing.parameter

end LeanLibrary.SignedPhaseGeometry
