module

public import LeanLibrary.ComplexDynamics.Tuning.FullGraph
public import LeanLibrary.ComplexDynamics.Tuning.NoEarlyMerge
public import LeanLibrary.ComplexDynamics.NestedWakes.Result

/-! First return of the angular windows and comparison of two marked prefixes. -/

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

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

/-- No orbit of a boundary direction enters the characteristic interval. -/
theorem edge_exclusion (h : WakeData a b m w) (hj : j ≤ m)
    (ht : t ∈ Ioo a b) (hx : s = a ∨ s = b) :
    direction t ≠ direction (angleAfter j s) := by
  have hh := (root_portrait h).2.choose_spec.gap j hj t ht
  rcases hx with rfl|rfl
  · exact hh.1
  · exact hh.2

private theorem edge_first (h : WakeData a b m w) (hi : 0 < i) (hj : i ≤ m)
    (hx : s = a ∨ s = b) : direction (angleAfter i s) ≠ direction s := by
  have hs : direction s ∈ parameterAccess w := by
    rw [root_access h]
    rcases hx with rfl|rfl <;> simp
  rw [angle_power]
  exact ((periodic_parameter_pair (root_portrait h).1 (wake_long h)).2 _ hs).2 i hi
    (Nat.lt_succ_of_le hj)

/-- Until the last doubling, even the *closed* thin windows cannot
enter the open characteristic arc. A crossing of an endpoint would put
its complementary iterate strictly inside the same arc. -/
theorem no_short_return (h : WakeData a b m w) (hu : u ∈ closedWindows a b m)
    (hi : 0 < i) (hj : i ≤ m) : squareIter i u ∉ gapArc a b := by
  have hw : ∃ v y : ℝ, (v = a ∨ v = b) ∧ y ∈ Icc a b ∧
      u = direction (v+(y-v)/(2:ℝ)^(m+1)) := by
    rcases hu with ⟨_,⟨y,hy,rfl⟩,rfl⟩|⟨_,⟨y,hy,rfl⟩,rfl⟩
    · exact ⟨a,y,Or.inl rfl,hy,rfl⟩
    · exact ⟨b,y,Or.inr rfl,hy,rfl⟩
  obtain ⟨v,y,hv,hy,rfl⟩ := hw
  rintro ⟨t,⟨hat,htb⟩,ht⟩
  let k := m+1-i
  have hik : i+k = m+1 := by omega
  have hk : k ≤ m := by omega
  let R := (2:ℝ)^k
  have hr : 0 < R := by unfold R; positivity
  let z := t-(y-v)/R
  have hz : direction z = direction (angleAfter i v) := by
    rw [← angle_power] at ht
    obtain ⟨l,hl⟩ := equal_phase_period ht
    have hh : z = angleAfter i v + l := by
      unfold z R
      rw [hl]
      unfold angleAfter
      rw [← hik,pow_add]
      field_simp
      ring
    rw [hh,direction_periodic]
  have hn : z ∉ Ioo a b := fun he => edge_exclusion h hj he hv hz
  have hd : z ≠ v := fun he => edge_first h hi hj hv (hz.symm.trans (congrArg direction he))
  have hs : v + R*(v-z) ∈ Ioo a b := by
    have he : R*(v-z) = R*(v-t) + (y-v) := by unfold z; field_simp; ring
    rw [he]
    rcases hv with rfl|rfl
    · have hzt : z ≤ t := sub_le_self _ (div_nonneg (sub_nonneg.mpr hy.1) hr.le)
      have hl : z < v := lt_of_le_of_ne (le_of_not_gt (fun hl => hn ⟨hl,hzt.trans_lt htb⟩)) hd
      constructor
      · linarith [mul_pos hr (sub_pos.mpr hl)]
      · linarith [mul_neg_of_pos_of_neg hr (sub_neg.mpr hat),hy.2]
    · have htz : t ≤ z := by
        unfold z
        linarith [show (y-v)/R ≤ 0 from div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hr.le]
      have hl : v < z := lt_of_le_of_ne (le_of_not_gt (fun hl => hn ⟨hat.trans_le htz,hl⟩)) hd.symm
      constructor
      · linarith [mul_pos hr (sub_pos.mpr htb),hy.1]
      · linarith [mul_neg_of_pos_of_neg hr (sub_neg.mpr hl)]
  have he : direction (R*z) = direction v := by
    change direction (angleAfter k z) = _
    rw [angle_power,hz,angle_power,← square_comp,hik]
    exact endpoint_fixed h (by rcases hv with rfl|rfl <;> simp)
  obtain ⟨l,hl⟩ := equal_phase_period he
  apply edge_exclusion h hk hs hv
  rw [show v + R*(v-z) = angleAfter k v + ↑(-l) by
    push_cast; change _ = R*v + _; linarith,direction_periodic]

theorem return_divides (h : WakeData a b m w) (hu : u ∈ angularCantor a b m)
    (hi : squareIter i u ∈ gapArc a b) : m+1 ∣ i := by
  apply Nat.dvd_of_mod_eq_zero
  have ht := Nat.mod_lt i (Nat.succ_pos m)
  by_contra hn
  apply no_short_return h (hu (i / (m+1))) (Nat.pos_of_ne_zero hn) (Nat.le_of_lt_succ ht)
  rw [← square_comp,Nat.div_add_mod]
  exact hi

theorem nested_gap (h : WakeData a b m w) (g : WakeData d e n r)
    (hr : r ∈ openWake a b w) : gapArc d e ⊆ gapArc a b := by
  intro u hu
  obtain ⟨_,_,_,ha,hb⟩ := h.witness
  obtain ⟨_,_,_,hd,he⟩ := g.witness
  have ht := (gap_excludes hd hu).1
  have he' := (parameter_ray_coord ht (show (0:ℝ) < 1 by norm_num)).1
  rw [← phase_value ht (show (0:ℝ) < 1 by norm_num),← exterior_window_iff ha hb he',
    ← wake_identification ha hb h.left h.right]
  apply wake_nesting h g hr
  apply subset_closure
  rw [wake_identification hd he g.left g.right]
  exact whole_window hd he ⟨u,hu,1,by norm_num,rfl⟩

/-- The angular test also works when the tested period is not
known in advance to be a multiple of the marked period. -/
theorem parabolic_cantor (h : WakeData a b m w) (hc : c ∈ returnLocus a b m w)
    (hu : u ∈ parameterAccess c) : u ∈ angularCantor a b m := by
  obtain ⟨hl,k,hk,hp⟩ := hu
  have he : periodicDirection ((m+1)*k) u := by
    refine ⟨hp.1,?_⟩
    rw [Nat.mul_comm,← iter_squareIter]
    exact (show IsFixedPt (squareIter k) u from hp.2).iterate _
  exact ((return_angle_iff h hk he hl).mpr hc).2

/-- Two open returns of a common direction, with the second wake
inside the first. No divisibility is assumed. -/
theorem nested_division (h : WakeData a b m w) (g : WakeData d e n r)
    (hr : r ∈ openWake a b w) (hc : c ≠ r) (ha : c ∈ returnLocus a b m w)
    (hb : c ∈ returnLocus d e n r) (hu : u ∈ parameterAccess c) : m+1 ∣ n+1 := by
  have hy := parabolic_cantor g hb hu
  have hv : u ∉ ({direction d,direction e} : Set ℂ) := by
    rw [← root_access g]
    exact fun h' => hc (parameter_landing_unique hu.1 h'.1)
  apply return_divides h (parabolic_cantor h ha hu)
  obtain ⟨_,k,hk,hp⟩ := hu
  have he : periodicDirection ((n+1)*k) u := by
    refine ⟨hp.1,?_⟩
    rw [Nat.mul_comm,← iter_squareIter]
    exact (show IsFixedPt (squareIter k) u from hp.2).iterate _
  have hx := interior_orbit g hk (show u ∈ returnAngles d e n k from ⟨he,hy⟩) hv 1
  rw [Nat.mul_one] at hx
  exact nested_gap h g hr (open_subset_gap g hx)

private theorem period_close (hi : 0 < i)
    (hs : periodicDirection i (direction s)) (ht : periodicDirection i (direction t))
    (hst : dist s t < 1 / (2:ℝ)^i) : s = t := by
  have hp := one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hi.ne'
  have hh : dist s t < 1 := hst.trans (by rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^i)]; simpa using hp)
  have he : dist s t < firstAngle i :=
    hst.trans (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  rw [Real.dist_eq] at he hh
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h)] at he hh
    linarith [periodic_spacing hi hs ht (direction_width h (by linarith))]
  · exact h
  · rw [abs_of_pos (sub_pos.mpr h)] at he hh
    linarith [periodic_spacing hi ht hs (direction_width h (by linarith))]

/-- At time q, a q-periodic completion in either coding has to be
the same. Angles in the two intervals may use different real lifts. -/
theorem prefix_root (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2)
    (hu : u ∈ angularCantor a b m) (hv : u ∈ angularCantor d e n)
    (hd : m+1 ∣ n+1) : r ∈ returnLocus a b m w := by
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < k := Nat.pos_of_ne_zero (fun he => by simp [he] at hk)
  obtain ⟨x,hx,hx'⟩ := orbit_in_arc h hu 0
  change u = direction x at hx'
  obtain ⟨z,_,p,hp',hl,hz,_,hd⟩ := angular_approximation h hx (hx' ▸ hu) hp
  have hper := hz.1
  rw [← pow_mul,← hk] at hd
  rw [← hk] at hper
  have hw : u ∈ closedWindows d e n := by simpa [squareIter] using hv 0
  have hg' := (root_portrait g).2.choose_spec
  have hw' : ∃ t y : ℝ, y ∈ Icc d e ∧ (t = d ∨ t = e) ∧
      u = direction (t+(y-t)/(2:ℝ)^(n+1)) := by
    rcases hw with ⟨_,⟨y,hy,rfl⟩,ht⟩|⟨_,⟨y,hy,rfl⟩,ht⟩
    · exact ⟨d,y,hy,Or.inl rfl,ht.symm⟩
    · exact ⟨e,y,hy,Or.inr rfl,ht.symm⟩
  obtain ⟨t,y,hy,ht,he⟩ := hw'
  obtain ⟨l,hxl⟩ := equal_phase_period (hx'.symm.trans he)
  have hl' : ParameterLands (direction t) r := ht.elim (fun h => h.symm ▸ g.left)
    (fun h => h.symm ▸ g.right)
  have ht' : periodicDirection (n+1) (direction t) := by
    rcases ht with rfl|rfl
    · exact period_of_return hg'.leftReturn
    · exact period_of_return hg'.rightReturn
  have hh' : dist x (t+l) ≤ (e-d)/(2:ℝ)^(n+1) := by
    rw [Real.dist_eq,hxl,show t+(y-t)/(2:ℝ)^(n+1)+l-(t+l) = (y-t)/(2:ℝ)^(n+1) by ring,
      abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(n+1))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases ht with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith [hy.1,hy.2]
  have hq : z = t+l := by
    apply period_close (Nat.succ_pos n) hper (by rwa [direction_periodic])
    refine lt_of_le_of_lt (dist_triangle z x (t+l)) ?_
    rw [dist_comm z x]
    refine lt_of_le_of_lt (add_le_add hd hh') ?_
    rw [← add_div]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [hq,direction_periodic] at hl
  exact parameter_landing_unique hl hl' ▸ hp'.1

end LeanLibrary.Tuning
