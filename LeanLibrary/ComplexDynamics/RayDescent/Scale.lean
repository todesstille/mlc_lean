module

public import LeanLibrary.ComplexDynamics.RayDescent.Lift

/-! RayDescent — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

/-- A terminal ray segment at height b and its connected lift to the
critical value. The equation is allowed only after later iterations. -/
def terminal (q n : ℕ) (c u : ℂ) (b : ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 (n+1:ℝ)) ∧ γ 0 = c ∧
    (∀ s ∈ Icc (0:ℝ) n, meet c ((quadraticMap c)^[q] (γ s)) (γ (s+1))) ∧
    potential c (γ n) = b ∧
    ∀ s ∈ Icc (n:ℝ) (n+1), b ≤ potential c (γ s) ∧ marked c u (γ s)

theorem terminal.ray (hu : periodicDirection q u) (hr : 0 < r)
    (ht : terminal q n c u ((2^q:ℝ)^n*r)) : parameterRay u r = c := by
  obtain ⟨γ,hc,h0,he,ha,hh⟩ := ht
  exact ray_from_tail hu hr hc h0 he ha (by rw [ha];exact hh)

theorem scale_choice (hq : 0 < q) (hr : 0 < r) (ht : r < h/(2^q:ℝ)^m) :
    ∃ n > m, (2^q:ℝ)^n*r ∈ Ico h (2^q*h) := by
  have ha : (1:ℝ) < 2^q := one_lt_pow₀ (by norm_num) hq.ne'
  have he : ∃ n : ℕ, h ≤ (2^q:ℝ)^n*r :=
    (((tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const hr).eventually
      (eventually_ge_atTop h)).exists
  have hb := Nat.find_spec he
  have hm : m < Nat.find he := by
    by_contra! hle
    rw [lt_div_iff₀' (by positivity)] at ht
    exact ht.not_ge (hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha.le hle) hr.le))
  refine ⟨Nat.find he,hm,hb,?_⟩
  have hl := lt_of_not_ge (Nat.find_min he (show Nat.find he-1 < Nat.find he by omega))
  have hs := mul_lt_mul_of_pos_left hl (show (0:ℝ) < 2^q by positivity)
  rwa [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)] at hs

theorem side_period (hq : 1 < q) {a : ℝ}
    (ha : a ∈ ({firstAngle q,2*firstAngle q} : Set ℝ)) : periodicDirection q (direction a) := by
  have hb : periodicDirection q (direction (firstAngle q)) := (first_lands hq).1.1
  rcases ha with rfl|ha
  · exact hb
  rw [mem_singleton_iff.mp ha,CharacteristicGap.angle_double]
  simpa [squareIter] using iterated_direction hb 1

end LeanLibrary.RayDescent
