module

public import LeanLibrary.ComplexDynamics.Schleicher.DeepWindows

/-! The directions whose full impressions meet a deep fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Metric Filter Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.TwoWakeSides
open LeanLibrary.FiniteRayCuts LeanLibrary.ParameterRayCuts LeanLibrary.PairComplement
open LeanLibrary.WindowFrontier LeanLibrary.SatelliteNesting LeanLibrary.SectorCoordinates
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.CriticalCoordinate
variable {x y z u v r w : ℂ} {B U M : Set ℂ} {P Q : Root}
  {α β s t : ℝ} {m n i j : ℕ}

open LeanLibrary.InnerDirections LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair
open LeanLibrary.RayExceptions LeanLibrary.RationalLanding LeanLibrary.RayPersistence
open LeanLibrary.Tuning.CriticalRay LeanLibrary.MilnorGeometry

open LeanLibrary.OutsideGap LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {S : ∀ i, LevelSector p B' θ roots i} {ε : ℝ}

/-- The parameter ray need not land. -/
def incident (x : ℂ) : Set ℂ := {u | ‖u‖ = 1 ∧ (impression u ∩ fiber x).Nonempty}

theorem incident_subset (hx : DeepReturns x) (hi : u ∈ incident x) :
    impression u ⊆ fiber x := by
  obtain ⟨hu,y,hy,hy'⟩ := hi
  obtain ⟨hd,hf⟩ := same_deep_fiber hx hy'
  exact (deep_impression hd hu hy).trans hf.subset

private theorem close_direction (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, |s-t| < δ → dist (direction s) (direction t) < ε := by
  have hc : Continuous direction := by unfold direction; fun_prop
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,fun s t hst => ?_⟩
  have ht := hh (show dist (s-t) 0 < δ by rwa [Real.dist_eq,sub_zero])
  rw [dist_eq_norm,angle_ratio,show direction 0 = 1 by simp [direction],
      div_sub_one (norm_ne_zero_iff.mp (by rw [direction_norm]; exact one_ne_zero)),
      norm_div,direction_norm,div_one] at ht
  rwa [dist_eq_norm]

theorem small_digit (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α β : ℝ} {w : ℂ} {m : ℕ}, WakeData α β m w → N ≤ m →
      ∀ {b : Bool} {u v : ℂ}, u ∈ digitArc α β m b → v ∈ digitArc α β m b → dist u v < ε := by
  obtain ⟨δ,hδ,hh⟩ := close_direction hε
  obtain ⟨N,hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2) |>.const_div_atTop 1 |>.eventually (gt_mem_nhds hδ)).exists
  refine ⟨N,?_⟩
  intro α β w m hw hm b u v hu hv
  have he : (β-α)/(2:ℝ)^(m+1) < δ := by
    refine lt_of_le_of_lt ?_ hN
    exact div_le_div₀ zero_le_one (by linarith [(root_portrait hw).2.choose_spec.upper])
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  cases b
  · rw [left_digit] at hu hv
    obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := hu
    obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hv
    unfold leftInner at hs' ht'
    exact hh _ _ (by rw [abs_lt]; constructor <;> linarith)
  · rw [right_digit] at hu hv
    obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := hu
    obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hv
    unfold rightInner at hs ht
    exact hh _ _ (by rw [abs_lt]; constructor <;> linarith)

theorem two_windows (hx : DeepReturns x) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α β : ℝ} {w : ℂ} {m : ℕ}, WakeData α β m w → N ≤ m →
      x ∈ returnLocus α β m w →
      incident x ⊆ ball (direction α) ε ∪ ball (direction β) ε := by
  obtain ⟨N,hN⟩ := small_digit hε
  refine ⟨N,?_⟩
  intro α β w m hw hm hc u hi
  obtain ⟨hu,z,hz,hz'⟩ := hi
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  have hi : z ∈ P.locus := periodic_inside hx (by rwa [P.locus_eq hw])
    ((deep_fibers hx).1.subset hz')
  rw [P.locus_eq hw] at hi
  have hh' := deep_window hw hi (same_deep_fiber hx hz').1 hu hz
  have hd := digit_bounds hw
  rcases hh' with ha | hb
  · exact Or.inl (hN hw hm ha (by rw [left_digit]; exact ⟨α,⟨le_rfl,hd.1.le⟩,rfl⟩))
  · exact Or.inr (hN hw hm hb (by rw [right_digit]; exact ⟨β,⟨hd.2.2.le,le_rfl⟩,rfl⟩))

/-- Three distinct angles cannot have impressions touching one deep fiber. -/
theorem incident_pair (hx : DeepReturns x) (hu : u ∈ incident x) (hv : v ∈ incident x)
    (hne : u ≠ v) : incident x = {u,v} := by
  refine Subset.antisymm ?_ (insert_subset hu (singleton_subset_iff.mpr hv))
  intro z hz
  by_contra hn
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
  let δ := min (dist u v) (min (dist z u) (dist z v))
  have hd : 0 < δ := lt_min (dist_pos.mpr hne)
    (lt_min (dist_pos.mpr hn.1) (dist_pos.mpr hn.2))
  obtain ⟨N,hN⟩ := two_windows hx (show 0 < δ/2 by positivity)
  obtain ⟨_,_,_,_,hw,hm,hc⟩ := hx N
  have hh := hN hw hm hc
  have bad {a b d : ℂ} (ha : a ∈ ball d (δ/2)) (hb : b ∈ ball d (δ/2))
      (hs : δ ≤ dist a b) : False := by
    linarith [mem_ball.mp ha,mem_ball.mp hb,dist_triangle_right a b d]
  obtain ⟨huv,hzu,hzv⟩ := (show δ ≤ dist u v ∧ δ ≤ dist z u ∧ δ ≤ dist z v from
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩)
  rcases hh hu with a|a <;> rcases hh hv with b|b <;> rcases hh hz with c|c <;>
    first | exact bad a b huv | exact bad c a hzu | exact bad c b hzv

theorem incident_cantor (hx : DeepReturns x) (hu : u ∈ incident x)
    (hw : WakeData α β m w) (hc : x ∈ returnLocus α β m w) : u ∈ angularCantor α β m := by
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  have hP : x ∈ P.locus := by rwa [P.locus_eq hw]
  apply (cantor_compact _ _ _).isClosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := two_windows hx hε
  obtain ⟨k,hk⟩ := high_copies_inside hP
  obtain ⟨a,b,j,r,hg,hj,hi,he⟩ := deep_nonroot hx (max k N)
  let Q : Root := ⟨r,j+1,(root_portrait hg).1⟩
  have hr : r ∈ returnLocus α β m w := by
    have hh := hk Q (show k ≤ j+1 by omega) (by rwa [Q.locus_eq hg]) he
    rw [Q.locus_eq hg,P.locus_eq hw] at hh
    exact hh (return_locus_compact hg).2.2
  rcases hN hg (by omega) hi hu with ha|hb
  · exact ⟨_,parabolic_cantor hw hr (by rw [root_access hg]; exact Or.inl rfl :
      direction a ∈ parameterAccess r),ha⟩
  · exact ⟨_,parabolic_cantor hw hr (by rw [root_access hg]; exact Or.inr rfl :
      direction b ∈ parameterAccess r),hb⟩

theorem incident_iff (hx : DeepReturns x) :
    u ∈ incident x ↔ ∀ {α β : ℝ} {w : ℂ} {m : ℕ}, WakeData α β m w →
      x ∈ returnLocus α β m w → u ∈ angularCantor α β m := by
  refine ⟨fun h _ _ _ _ => incident_cantor hx h,fun hh => ?_⟩
  obtain ⟨_,_,_,_,hw,_,hi⟩ := hx 0
  refine ⟨cantor_unit (hh hw hi),?_⟩
  by_contra hn
  have ho : IsClosed (impression u) := isClosed_setOfPred_clusterPt
  obtain ⟨N,hN⟩ := high_in_neighborhood hx ho.isOpen_compl (fun z hz h => hn ⟨z,h,hz⟩)
  obtain ⟨_,_,m,w,hg,hm,hc⟩ := hx N
  let P : Root := ⟨w,m+1,(root_portrait hg).1⟩
  obtain ⟨z,hz,hz'⟩ := angular_impression hg (hh hg hc)
  have he := hN P (show N ≤ m+1 by omega) (by rwa [P.locus_eq hg])
  rw [P.locus_eq hg] at he
  exact he hz hz'

theorem tower_incident (h : SatelliteChain p B' θ roots) (hi : ∀ i, x ∈ levelLocus S i) :
    incident x = ⋂ i, levelAngles S i := by
  refine Subset.antisymm (fun u hu => mem_iInter.mpr fun i =>
    incident_cantor (deep_of_levels h S hi) hu (S i).data.wake (hi i)) ?_
  intro u hu
  obtain ⟨z,hz,_,he⟩ := tower_impression h S hu
  exact ⟨cantor_unit (mem_iInter.mp hu 0),z,he,(satellite_fibers h hi).2.symm.subset hz⟩

end LeanLibrary.Schleicher
