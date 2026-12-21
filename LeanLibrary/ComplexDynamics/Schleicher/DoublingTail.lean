module

public import LeanLibrary.ComplexDynamics.Schleicher.SingleDirection

/-! The other alternative. Eventual period doubling gives exactly two incident directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Metric Filter Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.ReturnLocus LeanLibrary.WakePeriods LeanLibrary.InnerDirections
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteNesting LeanLibrary.TowerCriticalVisits
open LeanLibrary.RayExceptions LeanLibrary.PeriodicParameterPair
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.GapParameters

variable {x u : ℂ} {P Q : Root} {i : ℕ}
  {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {S : ∀ i, LevelSector p B' θ roots i}

private theorem two_periodic (h : periodicDirection 2 u) (hn : u ≠ 1) :
    u = direction (if circleBit u then 2/3 else 1/3) := by
  obtain ⟨t,ht,rfl⟩ := normalized_direction h.1
  have hp := h.2
  rw [← angle_power] at hp
  obtain ⟨k,hk⟩ := WindowPullback.equal_phase_period hp
  norm_num [angleAfter] at hk
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  have h1 : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have h2 : k < (3:ℤ) := by exact_mod_cast (show (k:ℝ) < 3 by linarith [ht.2])
  rw [bit_value ht]
  apply congrArg direction
  interval_cases k <;> norm_num at hk <;> simp only [decide_eq_true_eq] <;> split <;> linarith

private theorem doubling_bits (h : P ≠ cusp) (hp : P.time = 2) :
    bit h false 0 ≠ bit h true 0 := by
  let F := frame h
  have hg := (root_portrait F.wake).2.choose_spec
  have hh : F.m+1 = 2 := F.length.trans hp
  have ha := two_periodic (u := direction F.a) (hh ▸ period_of_return hg.leftReturn)
    (zero_off_arc F.wake (left_mem_Icc.mpr hg.lower.le))
  have hb := two_periodic (u := direction F.b) (hh ▸ period_of_return hg.rightReturn)
    (zero_off_arc F.wake (right_mem_Icc.mpr hg.lower.le))
  intro he
  have he' : circleBit (direction F.a) = circleBit (direction F.b) := by
    simpa [bit,ray,squareIter,edge] using he
  rw [he'] at ha
  exact hg.lower.ne (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le)
    (right_mem_Icc.mpr hg.lower.le) (ha.trans hb.symm))

private theorem separated_product (h : P ≠ cusp) (g : Q ≠ cusp)
    (hp : bit h false 0 ≠ bit h true 0) (hq : bit g false 0 ≠ bit g true 0) :
    bit (nonunit_tune h Q) false 0 ≠ bit (nonunit_tune h Q) true 0 := by
  have hh (j : Bool) : bit (nonunit_tune h Q) j 0 = bit h (bit g j 0) 0 := by
    simpa using bit_substitution h g j 0 0 P.positive
  rw [hh,hh]
  revert hq
  cases bit g false 0 <;> cases bit g true 0 <;> simp [hp,Ne.symm hp]

private theorem doubling_chain (h : SatelliteChain p B' θ roots)
    (h0 : p 0 = 1) (hd : ∀ i, (θ i).den = 2) (n : ℕ) (g : towerRoot S n ≠ cusp) :
    bit g false 0 ≠ bit g true 0 := by
  induction n with
  | zero =>
    apply doubling_bits g
    change (S 0).m+1 = 2
    rw [← (S 0).length,h.periods,h0,hd,one_mul]
  | succ i ih =>
    obtain ⟨T⟩ := tower_exists (shifted_chain h S i)
    have hq : towerRoot T 0 ≠ cusp := Root.nontrivial.mp (wake_long (T 0).data.wake)
    have hp : towerRoot S i ≠ cusp := Root.nontrivial.mp (wake_long (S i).data.wake)
    have ht : (towerRoot T 0).time = 2 := by
      change (T 0).m+1 = 2
      rw [← (T 0).length,(shifted_chain h S i).periods,hd]
      simp only [Nat.add_zero,reducedPeriod,Nat.div_self (all_positive h _),one_mul]
    have he := separated_product hp hq (ih hp) (doubling_bits hq ht)
    revert g
    rw [← show (towerRoot S i).tune (towerRoot T 0) = towerRoot S (i+1) from
      tower_product h S i T 0]
    intro _
    exact he

/-- Both branches selected immediately before the period-doubling
tail survive every subsequent restriction, hence survive the intersection. -/
theorem doubling_branches (h : SatelliteChain p B' θ roots)
    (hd : ∀ j, i < j → (θ j).den = 2) (hp : towerRoot S i ≠ cusp) (b : Bool) :
    ((⋂ j, levelAngles S j) ∩ digitArc (frame hp).a (frame hp).b (frame hp).m b).Nonempty := by
  let F := frame hp
  let W := digitArc F.a F.b F.m b
  have hw : IsClosed W := by
    have hc : Continuous direction := by unfold direction; fun_prop
    unfold W
    cases b
    · rw [left_digit]; exact (isCompact_Icc.image hc).isClosed
    · rw [right_digit]; exact (isCompact_Icc.image hc).isClosed
  obtain ⟨T⟩ := tower_exists (shifted_chain h S i)
  have he (k : ℕ) : (levelAngles S k ∩ W).Nonempty := by
    have hg : towerRoot T k ≠ cusp := Root.nontrivial.mp (wake_long (T k).data.wake)
    have h0 : reducedPeriod p i (i+0) = 1 := Nat.div_self (all_positive h _)
    have hb := doubling_chain (shifted_chain h S i) h0 (fun j => hd _ (by omega)) k hg
    obtain ⟨j,hj⟩ : ∃ j, bit hg j 0 = b := by
      by_cases hh : bit hg false 0 = b
      · exact ⟨false,hh⟩
      refine ⟨true,?_⟩
      revert hb hh
      cases bit hg false 0 <;> cases bit hg true 0 <;> cases b <;> decide
    let u := ray (nonunit_tune hp (towerRoot T k)) j
    have hu : u ∈ parameterAccess ((towerRoot S i).tune (towerRoot T k)).point := ray_mem _ _
    rw [tower_product h S i T k] at hu
    refine ⟨u,angular_nesting h S (show k ≤ i+k+1 by omega)
      (parabolic_cantor (S (i+k+1)).data.wake
        (return_locus_compact (S (i+k+1)).data.wake).2.2 hu),?_⟩
    have hr : readDigit F.a F.b F.m u = b := by
      simpa only [Nat.mul_zero,show squareIter 0 = id from funext fun _ => by simp [squareIter],
        id] using (ray_digits hp hg j 0).trans hj
    have ha : u ∈ closedWindows F.a F.b F.m := by
      simpa [squareIter] using ray_angular hp (towerRoot T k) j 0
    unfold W
    rw [← hr]
    rcases ha with ha|ha <;> rw [read_digit F.wake ha] <;> exact ha
  have hc (k : ℕ) : IsCompact (levelAngles S k ∩ W) := (cantor_compact _ _ _).inter_right hw
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun k => inter_subset_inter (angular_nesting h S (Nat.le_succ k)) (Subset.refl W))
    he (hc 0) (fun k => (hc k).isClosed)
  exact ⟨u,mem_iInter.mpr fun k => (mem_iInter.mp hu k).1,(mem_iInter.mp hu 0).2⟩

theorem two_directions (h : SatelliteChain p B' θ roots) (hi : ∀ i, x ∈ levelLocus S i)
    (hd : ∀ᶠ i in atTop, (θ i).den = 2) :
    ∃ u v, u ≠ v ∧ (⋂ i, levelAngles S i) = {u,v} ∧ incident x = {u,v} ∧
      frontier (fiber x) = impression u ∪ impression v ∧
      (impression u ∩ impression v).Nonempty := by
  obtain ⟨i,hh⟩ := eventually_atTop.1 hd
  have hp : towerRoot S i ≠ cusp := Root.nontrivial.mp (wake_long (S i).data.wake)
  have he := doubling_branches h (fun j hj => hh j hj.le) hp
  obtain ⟨u,hu,hu'⟩ := he false
  obtain ⟨v,hv,hv'⟩ := he true
  have hn : u ≠ v := fun e => disjoint_left.mp (digit_disjoint (frame hp).wake) hu' (e.symm ▸ hv')
  rw [← tower_incident h hi] at hu hv ⊢
  have hx := deep_of_levels h S hi
  have ha := incident_pair hx hu hv hn
  have hb : frontier (fiber x) = impression u ∪ impression v := by
    rw [boundary_impressions hx,ha]
    simp
  refine ⟨u,v,hn,ha,ha,hb,?_⟩
  obtain ⟨s,t,hs,_,hw⟩ := boundary_pair hx
  rw [hs] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hn (hu.trans hv.symm)).elim
  · rwa [show u = s from hu,show v = t from hv]
  · rwa [show u = t from hu,show v = s from hv,inter_comm]
  · exact (hn ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)).elim

/-- Exact dichotomy, including chains starting at arbitrary components. -/
theorem one_direction_iff (h : SatelliteChain p B' θ roots)
    (hi : ∀ i, x ∈ levelLocus S i) :
    (incident x).Subsingleton ↔ ∃ᶠ i in atTop, 2 < (θ i).den := by
  refine ⟨fun hs => ?_,one_direction h hi⟩
  by_contra hn
  have hd : ∀ᶠ i in atTop, (θ i).den = 2 := by
    filter_upwards [not_frequently.mp hn] with i hi
    have := h.large i
    omega
  obtain ⟨u,v,hne,_,he,_⟩ := two_directions h hi hd
  exact hne (hs (by rw [he]; exact Or.inl rfl) (by rw [he]; exact Or.inr rfl))


end LeanLibrary.Schleicher
