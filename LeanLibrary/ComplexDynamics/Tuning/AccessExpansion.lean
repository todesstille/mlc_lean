module

public import LeanLibrary.ComplexDynamics.Tuning.AccessCluster

/-! A continuous bounded curve cannot accumulate on a nontrivial set of co-landing directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem endpoint_intermediate (hc : ContinuousOn f (Ioi 0))
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ closedBall (0:ℂ) 1)
    (hu : u ∈ endPoints f) (hv : v ∈ endPoints f) {r : ℝ} (hr : 0 < r)
    (hg : Continuous g) (hd : r < dist (g v) (g u)) :
    ∃ z ∈ endPoints f, dist (g z) (g u) = r := by
  have hh := arc_crosses (hg.comp_continuousOn hc)
    (arc_inside (show g u ∈ endPoints (g ∘ f) from
      MapClusterPt.continuousAt_comp hg.continuousAt hu) hr)
    (arc_outside (show g v ∈ endPoints (g ∘ f) from
      MapClusterPt.continuousAt_comp hg.continuousAt hv) hd)
  obtain ⟨z,hz,hf⟩ := ((isCompact_closedBall (0:ℂ) 1).inter_right
    (isClosed_sphere (x := g u) (ε := r) |>.preimage hg)).exists_mapClusterPt_of_frequently
      (f := f) (hh.and_eventually hb |>.mono fun _ ht => ⟨ht.2,ht.1⟩)
  exact ⟨z,hf,mem_sphere.mp hz.2⟩

theorem unit_parallelogram (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u+v‖^2 + dist u v ^2 = 4 := by
  rw [dist_eq_norm,parallelogram_law_with_norm ℝ,hu,hv]
  norm_num

theorem quarter_turn (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : dist u v = Real.sqrt 2) :
    u^2 = -(v^2) := by
  have he := unit_parallelogram hu hv
  rw [hd,Real.sq_sqrt (by norm_num)] at he
  have hh := unit_parallelogram (u := u^2) (v := v^2)
    (by rw [norm_pow,hu,one_pow]) (by rw [norm_pow,hv,one_pow])
  rw [square_distance,mul_pow,hd,Real.sq_sqrt (by norm_num)] at hh
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

theorem expanding_endpoints (hc : ContinuousOn f (Ioi 0))
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ closedBall (0:ℂ) 1)
    (hn : ∀ u ∈ endPoints f, ‖u‖ = 1)
    (ha : ∀ n : ℕ, ∀ u ∈ endPoints f, ∀ v ∈ endPoints f,
      (squareIter n u)^2 ≠ -(squareIter n v)^2) :
    (endPoints f).Subsingleton := by
  intro a ha' b hb'
  have hu (n : ℕ) := power_direction_norm (hn _ ha') n
  have hv (n : ℕ) := power_direction_norm (hn _ hb') n
  have hd (n : ℕ) : dist (squareIter n a) (squareIter n b) ≤ Real.sqrt 2 := by
    by_contra! h
    obtain ⟨w,hw,he⟩ := endpoint_intermediate hc hb hb' ha' (by positivity)
      (g := squareIter n) (by unfold squareIter; fun_prop) h
    exact ha n _ hw _ hb' (quarter_turn (power_direction_norm (hn _ hw) n) (hv n) he)
  have he (n : ℕ) : (4/3:ℝ)^n * dist a b ≤ dist (squareIter n a) (squareIter n b) := by
    induction n with
    | zero => simp [squareIter]
    | succ n ih =>
      have hh := unit_parallelogram (hu n) (hv n)
      have hd' := pow_le_pow_left₀ dist_nonneg (hd n) 2
      rw [Real.sq_sqrt (by norm_num)] at hd'
      have hs : 4/3 ≤ ‖squareIter n a + squareIter n b‖ := by
        nlinarith [norm_nonneg (squareIter n a + squareIter n b)]
      have hs' (z : ℂ) : squareIter (n+1) z = (squareIter n z)^2 := by
        rw [squareIter,squareIter,pow_succ,pow_mul]
      rw [hs',hs',square_distance,pow_succ',mul_assoc]
      exact mul_le_mul hs ih (by positivity) (norm_nonneg _)
  by_contra hne
  obtain ⟨n,hg⟩ := pow_unbounded_of_one_lt (Real.sqrt 2 / dist a b)
    (show (1:ℝ) < 4/3 by norm_num)
  exact (not_lt.mpr ((he n).trans (hd n))) ((div_lt_iff₀ (dist_pos.mpr hne)).mp hg)

end LeanLibrary.Tuning
