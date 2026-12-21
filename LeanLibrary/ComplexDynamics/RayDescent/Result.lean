module

public import LeanLibrary.ComplexDynamics.RayDescent.Scale

/-! RayDescent — Result. -/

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

/-- The two physical lifts needed at a single scale. The terminal height
varies by a factor 2^q while the number of returns is unrestricted. -/
def lifts (q m : ℕ) (h B : ℝ) : Prop :=
  ∀ a ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∀ n > m,
    ∀ b ∈ Ico h (2^q*h), ∃ z : ℂ, ‖z‖ ≤ B ∧ terminal q n (plane q z) (direction a) b

theorem tails {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ q : ℕ in atTop, ∀ m h, lifts q m h B →
      ∀ a ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∀ r ∈ Ioo (0:ℝ) (h/(2^q:ℝ)^m),
        (q:ℝ)^3 * dist (parameterRay (direction a) r) (plane q 0) ≤ 42 * B := by
  filter_upwards [eventually_gt_atTop 1,MeridianArc.scale B] with q hq hs
  intro m h hl a ha r hr
  obtain ⟨n,hn,hb⟩ := scale_choice (by omega : 0 < q) hr.1 hr.2
  obtain ⟨z,hz,ht⟩ := hl a ha n hn _ hb
  rw [ht.ray (side_period hq ha) hr.1]
  refine (hs z 0 hz (by simpa using hB)).2.trans ?_
  rw [dist_zero_right]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

/-- Combination of the two scale regimes in Kapiamba (v1), Propositions
A and B. For the middle regime only the two exact angles are needed.
The cap at positive height has already been proved independently. -/
theorem primary_bound {B D : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ q : ℕ in atTop, ∃ (m : ℕ) (H : ℝ), lifts q m H B ∧
      ∀ a ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∀ r ∈ Ico (H/(2^q:ℝ)^m) (1/4^q), 0 < r →
        (q:ℝ)^3 * dist (parameterRay (direction a) r) (plane q 0) ≤ D) :
    ∃ C > (0:ℝ), ∀ᶠ q : ℕ in atTop,
      ∀ c ∈ closedWake (firstAngle q) (2*firstAngle q) (plane q 0),
        (q:ℝ)^3 * dist c (plane q 0) ≤ C := by
  obtain ⟨A,hA,hp⟩ := TruncatedWake.witness (show (0:ℝ) < 1 by norm_num)
  let C := max (A+1) (max (42*B) D)
  have hc : A < C := lt_of_lt_of_le (by linarith : A < A+1) (le_max_left _ _)
  refine ⟨C,hA.trans hc,?_⟩
  filter_upwards [tails hB,hp,h] with q ht hw hn
  obtain ⟨m,H,hl,hm⟩ := hn
  intro c hq
  by_contra! hbig
  obtain ⟨y,hy,r,hr,hr',hh,_⟩ := hw C hc c hq hbig
  apply hh.not_ge
  rcases lt_or_ge r (H/(2^q:ℝ)^m) with ha|ha
  · exact (ht m H hl y hy r ⟨hr.1,ha⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  exact (hm y hy r ⟨ha,hr'⟩ hr.1).trans ((le_max_right _ _).trans (le_max_right _ _))

end LeanLibrary.RayDescent
