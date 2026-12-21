module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Lift

/-! A fixed critical iterate reaches any sufficiently deep translation scale. -/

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

structure Entry (j : ℕ) (d : ℝ) : Prop where
  positive : 0 < d
  lower : d = minimum j/2
  small : ∀ i ≥ j, CriticalOrbit.rate i < tiny/2

theorem entry : ∃ j d, Entry j d := by
  obtain ⟨j,hj⟩ := eventually_atTop.1
    (rate_limit.eventually (gt_mem_nhds (half_pos tiny_pos)))
  exact ⟨j,minimum j/2,half_pos (minimum_pos _),rfl,hj⟩

def tracked (h : ℂ → ℂ) (a : ℂ) (n : ℕ) : Prop :=
  ∀ i ≤ n, ‖turn a * orbit h a i‖ < 3/20

theorem Entry.prefix (e : Entry j d) (n : ℕ) :
    ∃ r > 0, ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r,
      tracked h a (j+n) ∧ d ≤ ‖orbit h a j‖ ∧
        ∀ i ≤ n, ‖orbit h a (j+i)‖ ≤ tiny := by
  obtain ⟨r,hr,hf⟩ := finite_stability (j+n) (lt_min e.positive (half_pos tiny_pos))
  obtain ⟨s,hs,hg⟩ := Metric.continuousAt_iff.mp
    (turn_jet.1 0 (mem_univ _)).continuousAt (1/1000) (by norm_num)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro f hh b hb
  have ht := hf f hh b (ball_subset_ball (min_le_left _ _) hb)
  have hy := hg (lt_min_iff.mp (mem_ball.mp hb)).2
  rw [turn_jet.2.1,dist_eq_norm] at hy
  have hl (i : ℕ) (hx : i ≤ j+n) : ‖orbit f b i‖ ≤ ‖post f i‖ + tiny/2 := by
    linarith [(lt_min_iff.mp (ht i hx)).2,norm_sub_norm_le (orbit f b i) (post f i)]
  refine ⟨?_,?_,?_⟩
  · intro i hx
    have hu : ‖turn b‖ ≤ 1+1/1000 := by linarith [norm_sub_norm_le (turn b) 1,norm_one (α := ℂ)]
    rw [norm_mul]
    exact (mul_le_mul hu ((hl i hx).trans (add_le_add_left (post_upper hh i).2 _))
      (norm_nonneg _) (by norm_num)).trans_lt (by norm_num [tiny])
  · have hu := (lt_min_iff.mp (ht j (Nat.le_add_right _ _))).1
    rw [norm_sub_rev] at hu
    linarith [e.lower,post_lower hh j,norm_sub_norm_le (post f j) (orbit f b j)]
  · intro i hx
    linarith [hl (j+i) (Nat.add_le_add_left hx _),(post_upper hh (j+i)).1,
      e.small (j+i) (Nat.le_add_right _ _)]

theorem Entry.reaches (e : Entry j d) (n : ℕ) (hn : 128*exclusion d ≤ (n:ℝ)) :
    ∃ r > 0, ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 →
      tracked h a (j+n) ∧ ∃ v ∈ regularSet a, tau a (fixedPt h a) v = orbit h a (j+n) ∧
        ‖v-(n:ℂ)‖ ≤ (n:ℝ)/64 := by
  obtain ⟨r,hr,ht⟩ := e.prefix n
  obtain ⟨s,hs⟩ := angle_radius
  refine ⟨min r (min s (d/240)),lt_min hr (lt_min hs.pos (div_pos e.positive (by norm_num))),?_⟩
  intro f hh b hb hne
  obtain ⟨hr',hs',hd⟩ := (show ‖b‖ < r ∧ ‖b‖ < s ∧ ‖b‖ < d/240 from by
    simpa only [mem_ball_zero_iff,lt_min_iff] using hb)
  have hi := from_angles hs hh (mem_ball_zero_iff.mpr hs') hne
  obtain ⟨hc,hl,hu⟩ := ht f hh b (mem_ball_zero_iff.mpr hr')
  obtain ⟨w,hw,he,hv⟩ := short_lift hi e.positive hd.le hl
  obtain ⟨v,hv',hy,hm⟩ := orbit_lift hi hw he hu
  refine ⟨hc,v,hv',hy,?_⟩
  have hx := norm_sub_norm_le (v-n) w
  rw [sub_right_comm] at hx
  linarith

end LeanLibrary.CriticalTransit
