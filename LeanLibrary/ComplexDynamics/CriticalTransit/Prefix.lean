module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Disk

/-! Uniform entry control for finite critical prefixes, including the quadratic family. -/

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

theorem base_disk (hh : h ∈ baseClass) : Disk h 0 (3/20) :=
  ⟨by norm_num,(base_data hh).analytic.mono (ball_subset_ball (by norm_num)),large_univalence hh⟩

theorem post_upper (hh : h ∈ baseClass) (n : ℕ) :
    ‖post h n‖ ≤ CriticalOrbit.rate n ∧ ‖post h n‖ ≤ 4/27 := by
  have he : ‖post h n‖ ≤ CriticalOrbit.rate n :=
    (petal_iterated hh (show criticalValue ∈ petal from value_height.ge) n).2
  exact ⟨he,he.trans (by
    unfold CriticalOrbit.rate
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

def minimum (j : ℕ) : ℝ := (1/4:ℝ)^j*(4/27)

theorem minimum_pos (j : ℕ) : 0 < minimum j := by unfold minimum; positivity

theorem critical_step (h : ℂ → ℂ) (n : ℕ) : post h (n+1) = h (post h n) := iterate_succ_apply' _ _ _

theorem post_lower (hh : h ∈ baseClass) (n : ℕ) : minimum n ≤ ‖post h n‖ := by
  induction n with
  | zero => norm_num [minimum,post,criticalValue,norm_div]
  | succ n ih =>
    have hz : post h n ∈ ball (0:ℂ) (3/20) :=
      mem_ball_zero_iff.mpr (by linarith [(post_upper hh n).2])
    have he := ((base_disk hh).bounds hz).1
    rw [(base_data hh).tangent,(base_data hh).zero,sub_zero,sub_zero,norm_one,mul_one] at he
    rw [critical_step,minimum,pow_succ]
    unfold minimum at ih
    linarith

theorem uniform_lipschitz (hh : h ∈ baseClass) (hx : ‖x‖ ≤ 1/5) (hz : ‖z‖ ≤ 1/5) :
    ‖h x-h z‖ ≤ 3000*‖x-z‖ := by
  have ha := base_data hh
  have hc : closedBall (0:ℂ) (1/5) ⊆ ball 0 (1/2) := closedBall_subset_ball (by norm_num)
  refine (convex_closedBall (0:ℂ) (1/5)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => (ha.analytic _ (hc hw)).differentiableAt) ?_
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hx)
  intro w hw
  have hm : closedBall w (1/4) ⊆ ball (0:ℂ) (1/2) := by
    intro u hu
    exact mem_ball.mpr (by linarith [dist_triangle u w 0,mem_closedBall.mp hu,mem_closedBall.mp hw])
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    (ha.analytic.differentiableOn.diffContOnCl_ball hm)
    (fun _ hu => ha.bounded _ (hm (sphere_subset_closedBall hu)))).trans (by norm_num)

def orbit (h : ℂ → ℂ) (a : ℂ) := post (twist h (turn a))

theorem orbit_step (h : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    orbit h a (n+1) = h (turn a * orbit h a n) := critical_step _ _

theorem finite_stability (n : ℕ) (he : 0 < ε) :
    ∃ r > 0, ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, ∀ j ≤ n, ‖orbit h a j-post h j‖ < ε := by
  induction n generalizing ε with
  | zero =>
    exact ⟨1,one_pos,fun _ _ _ _ j hj => by
      rw [Nat.eq_zero_of_le_zero hj]; simpa [orbit,post]⟩
  | succ n ih =>
    let δ := min (1/1000) (ε/10000)
    have hd : 0 < δ := by unfold δ; positivity
    have hu : δ ≤ 1/1000 := min_le_left _ _
    have hl : δ ≤ ε/10000 := min_le_right _ _
    obtain ⟨r,hr,hf⟩ := ih hd
    obtain ⟨s,hs,hg⟩ := Metric.continuousAt_iff.mp
      (turn_jet.1 0 (mem_univ _)).continuousAt δ hd
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro f hh b hb j hj
    have ht := hf f hh b (ball_subset_ball (min_le_left _ _) hb)
    rcases Nat.lt_or_eq_of_le hj with hj'|hj'
    · exact (ht j (Nat.le_of_lt_succ hj')).trans (by linarith)
    subst j
    have hw := hg (lt_min_iff.mp (mem_ball.mp hb)).2
    rw [turn_jet.2.1,dist_eq_norm] at hw
    have hy := ht n le_rfl
    have hv := (post_upper hh n).2
    have hx : ‖orbit f b n‖ ≤ 1 := by linarith [norm_sub_norm_le (orbit f b n) (post f n)]
    have hp : ‖turn b * orbit f b n - post f n‖ ≤ 2*δ := by
      rw [show turn b * orbit f b n - post f n =
        (turn b-1)*orbit f b n + (orbit f b n-post f n) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (turn b-1))]
    rw [orbit_step,critical_step]
    exact (uniform_lipschitz hh
      (by linarith [norm_sub_norm_le (turn b * orbit f b n) (post f n)])
      (by linarith)).trans_lt (by linarith)

end LeanLibrary.CriticalTransit
