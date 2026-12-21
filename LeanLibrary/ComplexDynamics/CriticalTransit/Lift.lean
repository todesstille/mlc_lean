module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Prefix

/-! Lifting a finite critical segment without approaching the second fixed point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {d : ℝ} {j : ℕ}

theorem short_lift (hi : Input h a) (hd : 0 < d) (hu : ‖a‖ ≤ d/240) (hx : d ≤ ‖x‖) :
    ∃ w ∈ regularSet a, tau a (fixedPt h a) w = x ∧ ‖w‖ < exclusion d := by
  have hn : x ∈ punctures (fixedPt h a) := by
    refine ⟨norm_pos_iff.mp (hd.trans_le hx),?_⟩
    rintro rfl
    linarith [hi.upper]
  obtain ⟨v,hv,he⟩ := tau_onto hi.nonzero (fixed_location hi).1 hn
  obtain ⟨k,hk⟩ := logarithm_sheet (w := v) hi.nonzero
  have ht := large_projection hd hi.upper hv (hx.trans_eq (congrArg norm he.symm))
  have hl := near_period hi.nonzero hd ht (distance_product hk (factor_close hd hu ht))
  have hw : v-k/a ∈ regularSet a := by
    have hu := (factor_eq (v := v) (w := v-k/a) hi.nonzero).mpr ⟨k,by ring⟩
    change CylinderProjection.factor a (v-k/a) ≠ 1
    rw [← hu]
    exact hv
  exact ⟨_,hw,((deck hi.nonzero (fixed_location hi).1 hv hw).mpr ⟨k,by ring⟩).symm.trans he,hl⟩

def tiny : ℝ := 1/10^16

theorem tiny_pos : 0 < tiny := by norm_num [tiny]

theorem near_unit (hi : Input h a) (hz : ‖z‖ ≤ tiny) :
    z ∈ localDisk ∧ ‖increment h a z-1‖ ≤ 1/128 := by
  have ht : z ∈ LiftBounds.inner :=
    mem_closedBall_zero_iff.mpr (hz.trans (by norm_num [tiny,radius]))
  have ha := increment_analytic hi
  have hd := inner_lipschitz ha inner_subset.1
    (fun _ hw => derivative_bound ha (fun _ hx => increment_bounded hi hx) hw) inner_subset.2.1 ht
  rw [(increment_ends hi).1,sub_zero] at hd
  refine ⟨inner_subset.1 ht,hd.trans ?_⟩
  norm_num [cauchyBound,tiny] at hz ⊢
  linarith

theorem orbit_lift (hi : Input h a) (hw : w ∈ regularSet a)
    (ht : tau a (fixedPt h a) w = orbit h a j)
    (hu : ∀ i ≤ n, ‖orbit h a (j+i)‖ ≤ tiny) :
    ∃ v ∈ regularSet a, tau a (fixedPt h a) v = orbit h a (j+n) ∧
      ‖v-w-(n:ℂ)‖ ≤ (n:ℝ)/128 := by
  induction n with
  | zero => exact ⟨w,hw,ht,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,he,hd⟩ := ih (fun i hx => hu i (Nat.le_succ_of_le hx))
    have hb := hu n (Nat.le_succ n)
    rw [← he] at hb
    obtain ⟨hl,hr⟩ := near_unit hi hb
    obtain ⟨hv',he'⟩ := commutes hi (show v ∈ liftDomain h a from ⟨hv,hl⟩)
    rw [he] at he'
    refine ⟨_,hv',?_,?_⟩
    · rw [← Nat.add_assoc,orbit_step]
      exact he'
    · unfold liftMap
      push_cast
      rw [show v+increment h a (tau a (fixedPt h a) v)-w-(n+1) =
        (v-w-n)+(increment h a (tau a (fixedPt h a) v)-1) by ring]
      exact (norm_add_le _ _).trans (by linarith)

end LeanLibrary.CriticalTransit
