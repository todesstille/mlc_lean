module

public import LeanLibrary.ComplexDynamics.Tuning.LastDigits

/-! Projection of the characteristic rays through a genuine hybrid chart. -/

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
open LeanLibrary.RationalLanding LeanLibrary.FiniteClusterLimit LeanLibrary.RayPersistence
open LeanLibrary.MilnorGeometry LeanLibrary.ClosedRay LeanLibrary.QuadraticRigidity

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

variable {x y z : ℂ} {k : ℕ} {A : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {U : Set ℂ}


namespace AccessMap

variable (f : AccessMap a b m r c H A) (h : WakeData a b m w)
  (hf : Surgery.Realizes ((quadraticMap r)^[m+1]) (trapped r (m+1) U) c H)

include f h hf in
theorem aligned_order {x y : ℝ} (hu : u ∈ angularCantor a b m) (hv : v ∈ angularCantor a b m)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hx' : direction x = u) (hy' : direction y = v)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs' : direction s = A u) (ht' : direction t = A v) (hst : A u ≠ A v) :
    x < y ↔ s < t := by
  have he : direction 0 = 1 := by simp [direction]
  have hu' : A u ≠ 1 := hs' ▸ he ▸ Ne.symm (arc_end_distinct hs.1 (by linarith [hs.2]))
  have hv' : A v ≠ 1 := ht' ▸ he ▸ Ne.symm (arc_end_distinct ht.1 (by linarith [ht.2]))
  have hn {p : ℝ} {z : ℂ} (hp : p ∈ Icc a b) (hp' : direction p = z) (hz : A z ≠ 1) :
      a < p := hp.1.lt_of_ne (by rintro rfl; exact hz (f.endpoint h (Or.inl hp'.symm)))
  have hh : direction a ∈ ({direction a,direction b} : Set ℂ) := by simp
  have ha := f.endpoint h hh
  have ho := f.order hf (endpoint_cantor h hh) hu hv (ha.trans_ne (Ne.symm hu')) hst
    (hv'.trans_eq ha.symm)
  rw [ha,← hs',← ht',← hx',← hy'] at ho
  have hb := (root_portrait h).2.choose_spec.upper
  constructor
  · intro hxy
    exact ordered_at_zero hs ht (ho.trans (ordered_sum (hn hx hx' hu') hxy (hy.2.trans_lt hb)))
  intro hst'
  by_contra! hle
  have hlt : y < x := hle.lt_of_ne (fun he' => hst (congrArg A (hx'.symm.trans
    ((congrArg direction he'.symm).trans hy'))))
  rw [reversed_sum (direction a),ordered_sum (hn hy hy' hv') hlt (hx.2.trans_lt hb)] at ho
  have hh' := ordered_sum hs.1 hst' (by linarith [ht.2])
  rw [he] at hh'
  linarith [Real.pi_pos]

include f h hf in
theorem avoids_edges (g : WakeData d e n r) (hr : r ≠ w)
    (hp : n+1 = (m+1)*N) (hu : u ∈ angularCantor a b m)
    (he : u ∈ ({direction d,direction e} : Set ℂ)) : avoidsAnchor (A u) := by
  have ht := he
  rw [← root_access g] at ht
  have hv := ((periodic_parameter_pair (root_portrait g).1 (wake_long g)).2 u ht).1
  rw [hp] at hv
  apply periodic_avoids (Nat.pos_of_ne_zero (show N ≠ 0 by intro h'; simp [h'] at hp))
    (f.periodic (show u ∈ returnAngles a b m N from ⟨hv,hu⟩))
  intro hb
  have hw := (f.anchor_iff h hf hu).mp hb
  rw [← root_access h] at hw
  exact hr (parameter_landing_unique ht.1 hw.1)

theorem normalized_nonzero (hu : ‖u‖ = 1) (hn : u ≠ 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, direction t = u := by
  obtain ⟨t,ht,ht'⟩ := normalized_direction hu
  exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact hn (by rw [← ht']; simp [direction])),ht.2⟩,ht'⟩

include f h hf in
theorem projected_exclusion {l : ℤ} (g : WakeData d e n r)
    (hl : ∀ t ∈ Icc d e, t+l ∈ Icc a b)
    (hu : direction d ∈ angularCantor a b m) (hv : direction e ∈ angularCantor a b m)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs' : direction s = A (direction d)) (ht' : direction t = A (direction e))
    (hi : (m+1)*i ≤ n) {p : ℝ} (hp : p ∈ Ioo s t)
    {q : ℝ} (hq : q = d ∨ q = e) :
    direction p ≠ squareIter i (A (direction q)) := by
  intro he
  have hg := (root_portrait g).2.choose_spec
  have hx : direction q ∈ angularCantor a b m := by rcases hq with rfl|rfl <;> assumption
  rw [← f.iterate hx] at he
  have hy := cantor_forward hx i
  obtain ⟨z,hz,hz'⟩ := orbit_in_arc h hy 0
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans hp.1,hp.2.trans ht.2⟩
  have hdz := (f.aligned_order h hf hu hy (hl _ (left_mem_Icc.mpr hg.lower.le)) hz
    (direction_periodic d l) hz'.symm hs hp' hs' he
    (by rw [← hs',← he]; exact arc_end_distinct hp.1 (by linarith [hs.1,hp'.2]))).mpr hp.1
  have hze := (f.aligned_order h hf hy hv hz (hl _ (right_mem_Icc.mpr hg.lower.le))
    hz'.symm (direction_periodic e l) hp' ht he ht'
    (by rw [← ht',← he]; exact arc_end_distinct hp.2 (by linarith [ht.2,hp'.1]))).mpr hp.2
  apply edge_exclusion (t:=z-l) g hi ⟨by linarith,by linarith⟩ hq
  rw [angle_power,show z-(l:ℝ) = z+↑(-l) by simp [sub_eq_add_neg],direction_periodic]
  exact hz'.symm


include f h hf in
theorem projected_pair {D V : Set ℂ} (M : Geometry r a b m x y U D V)
    (g : WakeData d e n r) (hh : b-a < 1/2) (hg : e-d < 1/2)
    (hr : r ≠ w) (hl : r ∈ returnLocus a b m w)
    (hp : n+1 = (m+1)*(k+1)) (hc : Parabolic (k+1) c) :
    ∃ s t : ℝ, WakeData s t k c ∧ direction s = A (direction d) ∧ direction t = A (direction e) := by
  obtain ⟨z,hz⟩ := (root_portrait g).2
  obtain ⟨l,hlt⟩ := align_nested h g hh hg hl
  have hu := parabolic_cantor h hl (show direction d ∈ parameterAccess r by rw [root_access g]; simp)
  have hv := parabolic_cantor h hl (show direction e ∈ parameterAccess r by rw [root_access g]; simp)
  have hi := f.avoids_edges h hf g hr hp hu (Or.inl rfl)
  have hj := f.avoids_edges h hf g hr hp hv (Or.inr rfl)
  have hne : A (direction d) ≠ A (direction e) :=
    fun he => arc_end_distinct hz.lower hz.upper (f.decode h hf f hf hu hv he hi)
  obtain ⟨s,hs,hs'⟩ := normalized_nonzero (f.unit hu) (by simpa [squareIter] using hi 0)
  obtain ⟨t,ht,ht'⟩ := normalized_nonzero (f.unit hv) (by simpa [squareIter] using hj 0)
  have hst := (f.aligned_order h hf hu hv (hlt _ (left_mem_Icc.mpr hz.lower.le))
    (hlt _ (right_mem_Icc.mpr hz.lower.le)) (direction_periodic d l) (direction_periodic e l)
    hs ht hs' ht' hne).mp (add_lt_add_left hz.lower _)
  have hld := hz.landing.left.landing
  have hre := hz.landing.right.landing
  obtain ⟨_,⟨z',hz',htm⟩,_⟩ := landing_parabolic (Nat.succ_pos n)
    (period_of_return hz.leftReturn) g.left
  have hn := landing_unique hz' hld
  subst z'
  rw [Nat.succ_eq_add_one,hp] at htm
  have hw := (neutral_transfer hf (cantor_lands M f.source.parameter hu hld) (Nat.succ_pos k)).mp htm
  have hs0 := f.tip hu hld
  have ht0 := f.tip hv hre
  rw [← hs'] at hs0
  rw [← ht'] at ht0
  have ha := (parabolic_all_angles hc hw).2.2.2 _ hs0
  have hb := (parabolic_all_angles hc hw).2.2.2 _ ht0
  have h1 := (angle_power (k+1) s).trans ha.1.2
  have h2 := (angle_power (k+1) t).trans hb.1.2
  have ho := unit_regular hw
  have hm := parabolic_in_set hc
  refine ⟨s,t,wake_at_parabolic hc hw ?_,hs',ht'⟩
  refine ⟨⟨hm,ho,ho 0,⟨chosen_chart hm,hs0.1,hs0.2⟩,⟨chosen_chart hm,ht0.1,ht0.2⟩⟩,
    hst,by linarith [hs.1,ht.2],h1,h2,period_first ha,?_,?_⟩
  · intro j hkj p hpp
    have hjk : (m+1)*j ≤ n := by
      have := Nat.mul_le_mul_left (m+1) hkj
      rw [Nat.mul_succ] at hp
      omega
    rw [angle_power,angle_power,hs',ht']
    exact ⟨f.projected_exclusion h hf g hlt hu hv hs ht hs' ht' hjk hpp (Or.inl rfl),
      f.projected_exclusion h hf g hlt hu hv hs ht hs' ht' hjk hpp (Or.inr rfl)⟩
  · rw [angle_next] at h1 h2
    apply minimal_by_bits ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩ hst h1 h2
    rw [angle_power,angle_power,hs',ht',← f.iterate hu,← f.iterate hv]
    have hn' {v : ℂ} (hv : v ∈ angularCantor a b m) (hj : avoidsAnchor (A v)) :
        A (squareIter ((m+1)*k) v) ^ 2 ≠ 1 := by
      rw [f.iterate hv]
      have hx := hj (k+1)
      rw [square_comp] at hx
      simpa only [squareIter,pow_one] using hx
    rw [f.bit h hf (cantor_forward hu _) (hn' hu hi),f.bit h hf (cantor_forward hv _) (hn' hv hj)]
    exact different_last_digit h g hh hg hl hp

end AccessMap

end LeanLibrary.Tuning
