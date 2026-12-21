module

public import LeanLibrary.ComplexDynamics.Tuning.BlockTrace

/-! The last binary digits of a projected parabolic pair must differ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.ClosedWake
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.RayExceptions LeanLibrary.WakeBoundary
open LeanLibrary.PeriodicParameterLanding LeanLibrary.FiniteRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ReturnLocus LeanLibrary.OrientedSectors LeanLibrary.PeriodicSpacing
open LeanLibrary.UnitFractionOrbit LeanLibrary.CharacteristicPair

open LeanLibrary.FiniteExceptions LeanLibrary.CenterRootBijection LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParameterFibers LeanLibrary.SatelliteWakeMark

open LeanLibrary.WindowFrontier LeanLibrary.CanonicalRays LeanLibrary.SectorCuts LeanLibrary.MinimumArc
open LeanLibrary.OrbitTurnSum LeanLibrary.TrappedReturn LeanLibrary.ParabolicWake
open LeanLibrary.MilnorGeometry LeanLibrary.ClosedRay LeanLibrary.QuadraticRigidity

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

variable {x y z : ℂ} {k : ℕ} {A : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {U : Set ℂ}

/-- The two last outer digits cannot agree. Otherwise their last
ordinary inverse branches would give the forbidden half-length gap. -/
theorem different_last_digit (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hr : r ∈ returnLocus a b m w)
    (hp : n+1 = (m+1)*(k+1)) :
    readDigit a b m (squareIter ((m+1)*k) (direction d)) ≠
      readDigit a b m (squareIter ((m+1)*k) (direction e)) := by
  obtain ⟨l,hl⟩ := align_nested h g hh hg hr
  have hc := (root_portrait g).2.choose_spec
  have hf (z : ℝ) (hz : z = d ∨ z = e) :
      squareIter ((m+1)*k) (direction z) =
        direction (pullAngle a b m (readDigit a b m (squareIter ((m+1)*k) (direction z))) (z+l)) := by
    have hu : direction z ∈ parameterAccess r := by
      rw [root_access g]
      rcases hz with rfl|rfl <;> simp
    have hq := (periodic_parameter_pair (root_portrait g).1 (wake_long g)).2 _ hu
    have hs := parabolic_cantor h hr hu
    let j := readDigit a b m (squareIter ((m+1)*k) (direction z))
    have hj : squareIter ((m+1)*k) (direction z) ∈ digitArc a b m j := by
      unfold j
      rcases hs k with hx|hx <;> rw [read_digit h hx] <;> assumption
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := hj
    have hx := congrArg (squareIter (m+1)) he
    rw [pull_direction h,← square_comp,← Nat.mul_succ,← hp,hq.1.2] at hx
    have hz' : z ∈ Icc d e := by rcases hz with rfl|rfl <;> simp [hc.lower.le]
    have heq := gap_injective (root_portrait h).2.choose_spec.upper ht (hl z hz')
      (by rw [direction_periodic,hx])
    rw [heq] at he
    exact he.symm
  have he (z : ℝ) (hz : z = d ∨ z = e) :
      direction (angleAfter n z) = direction (angleAfter m
        (pullAngle a b m (readDigit a b m (squareIter ((m+1)*k) (direction z))) (z+l))) := by
    rw [angle_power,angle_power,← hf z hz,← square_comp]
    congr 1
    rw [Nat.mul_succ] at hp
    omega
  intro hij
  have hu := he d (Or.inl rfl)
  have hv := he e (Or.inr rfl)
  rw [hij] at hu
  apply exclude_short hc.lower hc.minimal
  rw [hu,hv]
  apply short_previous hc.lower hc.upper
  congr 1
  unfold pullAngle angleAfter
  rw [pow_succ]
  field_simp
  ring

theorem unit_lift_unique {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (he : direction s = direction t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (arc_end_distinct h (by linarith [hs.1,ht.2]) he).elim
  · exact h
  · exact (arc_end_distinct h (by linarith [ht.1,hs.2]) he.symm).elim

private theorem half_binary {a s : ℝ} (hs : s ∈ Ico (0:ℝ) 1)
    (he : direction (2*a) = direction s) :
    direction a = direction ((s + if circleBit (direction a) then 1 else 0)/2) := by
  obtain ⟨x,hx,hx'⟩ := normalized_direction (direction_norm a)
  have hh : direction (2*x) = direction s := by rw [angle_double,hx',← angle_double,he]
  rw [← hx',bit_value hx]
  by_cases h : 1/2 ≤ x
  · have hq : direction (2*x-1) = direction s := by
      simpa only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg,hh] using
        (direction_periodic (2*x) (-1)).trans hh
    have hv := unit_lift_unique (s:=2*x-1) ⟨by linarith,by linarith [hx.2]⟩ hs hq
    simp only [decide_eq_true h,ite_true]
    congr 1
    linarith
  · have hv := unit_lift_unique (s:=2*x) ⟨by linarith [hx.1],by linarith⟩ hs hh
    simp only [decide_eq_false h,Bool.false_eq_true,ite_false]
    congr 1
    linarith

theorem minimal_by_bits {x y : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hst : s < t) (hx : direction (2*x) = direction s) (hy : direction (2*y) = direction t)
    (hd : circleBit (direction x) ≠ circleBit (direction y))
    (p : ℝ) (hw : angularWidth (direction x) (direction y) p) : t-s ≤ p := by
  have hx' := half_binary hs hx
  have hy' := half_binary ht hy
  have hh : direction (y+(1-(t-s))/2) = direction x := by
    obtain ⟨l,hl⟩ := equal_phase_period hy'
    generalize circleBit (direction y) = v at hl hd
    rw [hx']
    generalize circleBit (direction x) = u at hd ⊢
    cases u <;> cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hl hd ⊢
    · exact (hd rfl).elim
    · rw [show y+(1-(t-s))/2 = (s+0)/2 + ↑(l+1) by push_cast; linarith,direction_periodic]
    · rw [show y+(1-(t-s))/2 = (s+1)/2 + ↑l by linarith,direction_periodic]
    · exact (hd rfl).elim
  have ht' : t < s+1 := by linarith [ht.2,hs.1]
  rw [unique_width hw (width_reverse (long_previous hst ht' hh))]
  unfold previousWidth
  linarith

/-- The order on the projected circle is cut at the principal access. -/
theorem ordered_at_zero {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (h : cyclicSum 1 (direction p) (direction q) = -Real.pi) : p < q := by
  have he : direction 0 = 1 := by simp [direction]
  rcases lt_trichotomy p q with ht|ht|ht
  · exact ht
  · rw [ht] at h
    linarith [reversed_sum 1 (direction q) (direction q),Real.pi_pos]
  · have hh := ordered_sum hq.1 ht (by linarith [hp.2])
    rw [he] at hh
    rw [reversed_sum,hh] at h
    linarith [Real.pi_pos]

/-- Orient the characteristic pair of a root by the side missing
the zero angle, even for an arbitrary real lift of the interval. -/
theorem wake_order (h : WakeData a b m w) :
    cyclicSum 1 (direction a) (direction b) = -Real.pi := by
  have he : direction 0 = 1 := by simp [direction]
  have hc : (1:ℂ) ∈ parameterAccess (1/4) := by rw [cusp_access]; exact rfl
  have hn : (1:ℂ) ∉ ({direction a,direction b} : Set ℂ) := by
    rw [← root_access h]
    intro ht
    exact return_not_cusp h (return_locus_compact h).2.2 (parameter_landing_unique ht.1 hc.1)
  have ho : (1:ℂ) ∉ gapArc a b := by
    intro ht
    have hw := gap_lands_in_wake h (parabolic_in_set cusp_formal) hc.1 ht
    rw [wake_formula h] at hw
    exact beyond_cardioid h ((hw.resolve_left
      (Ne.symm (return_not_cusp h (return_locus_compact h).2.2))).2) rfl
  obtain ⟨p,hp,hp'⟩ := LeanLibrary.SectorCoordinates.lift_angle 0 a
  rw [he] at hp'
  have hg := (root_portrait h).2.choose_spec
  have ha : a < p := hp.1.lt_of_ne (by
    rintro rfl; exact hn (Or.inl hp'.symm))
  have hb : b < p := lt_of_not_ge (fun hu => hu.eq_or_lt.elim
    (fun hx => hn (Or.inr (show (1:ℂ) = direction b from by rw [← hx,hp']))) (fun hx => ho ⟨p,⟨ha,hx⟩,hp'⟩))
  rw [cycle_sum,← hp']
  exact ordered_sum hg.lower hb hp.2

theorem ordered_pair_unique (h : WakeData d e n w) (g : WakeData a b m w) :
    direction d = direction a ∧ direction e = direction b := by
  have hx := (root_access h).symm.trans (root_access g)
  have hl : direction d ∈ ({direction a,direction b} : Set ℂ) := by rw [← hx]; simp
  have hr : direction e ∈ ({direction a,direction b} : Set ℂ) := by rw [← hx]; simp
  have hn := arc_end_distinct (root_portrait h).2.choose_spec.lower
    (root_portrait h).2.choose_spec.upper
  change direction d = direction a ∨ direction d = direction b at hl
  change direction e = direction a ∨ direction e = direction b at hr
  rcases hl with h1|h1 <;> rcases hr with h2|h2
  · exact (hn (h1.trans h2.symm)).elim
  · exact ⟨h1,h2⟩
  · have ho := wake_order h
    rw [h1,h2,reversed_sum,wake_order g] at ho
    linarith [Real.pi_pos]
  · exact (hn (h1.trans h2.symm)).elim

end LeanLibrary.Tuning
