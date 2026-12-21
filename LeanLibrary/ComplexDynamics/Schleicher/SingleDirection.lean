module

public import LeanLibrary.ComplexDynamics.Schleicher.RealPair

/-! The limiting angle in satellite towers with infinitely many non-doubling steps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Metric Filter Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.ReturnLocus LeanLibrary.WakePeriods LeanLibrary.InnerDirections
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteNesting LeanLibrary.TowerCriticalVisits
open LeanLibrary.MilnorGeometry
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.GapParameters

variable {x u : ℂ} {P Q : Root} {i : ℕ}
  {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {S : ∀ i, LevelSector p B' θ roots i}

/-- The first bit of the factor picks a single branch of the prefix
for every angle whose impression touches the fiber. -/
theorem incident_branch (hx : DeepReturns x) (h : P ≠ cusp) (g : Q ≠ cusp)
    (hi : x ∈ (P.tune Q).locus) (he : bit g false 0 = bit g true 0) :
    incident x ⊆ digitArc (frame h).a (frame h).b (frame h).m (bit g false 0) := by
  intro u hu
  let F := frame h
  let K := frame (nonunit_tune h Q)
  rw [(P.tune Q).locus_eq K.wake] at hi
  have hh : u ∈ closedWindows K.a K.b K.m := by
    simpa [squareIter] using incident_cantor hx hu K.wake hi 0
  obtain ⟨j,hj⟩ : ∃ j, u ∈ digitArc K.a K.b K.m j := by
    rcases hh with ha | hb
    · exact ⟨false,ha⟩
    · exact ⟨true,hb⟩
  have hb := block_branch F.wake K.wake F.narrow K.narrow
    (StraightensTo.source (tune_spec h Q) F.wake) (N := Q.time)
    (by rw [K.length,F.length,tune_time]) hj ⟨0,Q.positive⟩
  change u ∈ digitArc F.a F.b F.m (readDigit F.a F.b F.m (ray (nonunit_tune h Q) j)) at hb
  have hr := ray_digits h g j 0
  rw [Nat.mul_zero,show squareIter 0 = id from funext fun _ => by simp [squareIter],id] at hr
  rw [show readDigit F.a F.b F.m (ray (nonunit_tune h Q) j) = bit g false 0 from
    hr.trans (by cases j; exact rfl; exact he.symm)] at hb
  exact hb

private theorem next_pair (h : SatelliteChain p B' θ roots)
    (T : ShiftSectors S i) (g : towerRoot T 0 ≠ cusp) (hd : 2 < (θ (i+1)).den) :
    bit g false 0 = bit g true 0 := by
  have hs := shifted_chain h S i
  have h0 : reducedPeriod p i (i+0) = 1 := by
    simp only [Nat.add_zero,reducedPeriod]
    exact Nat.div_self (all_positive h _)
  have hl : 2 < (T 0).m+1 := by
    rw [← (T 0).length,hs.periods 0,h0,one_mul]
    exact hd
  obtain ⟨y,_,hy⟩ := tower_exists_parameter hs T
  have hn := deep_nonparabolic (deep_of_levels hs T (fun j => (hy j).1)) (towerRoot T 0)
  have ho := (((return_locus_iff (T 0).data.wake).mp (hy 0).1).resolve_left hn).1
  have hp := (finite_mark hs (hy 0).1 le_rfl).2.2.1
  rw [(T 0).data.branch.label ho,h0] at hp
  have hf := isPeriodicPt_minimalPeriod (quadraticMap y) (wakeMark (T 0).a y)
  rw [hp] at hf
  have hb := primary_bits (T 0).data.wake ho hf hl
  obtain ⟨ha,hb'⟩ := ordered_pair_unique (frame g).wake (T 0).data.wake
  simpa [bit,ray,squareIter,edge,ha,hb'] using hb

/-- No lower bound on the frequency is required. The initial
component and the numerators are unrestricted. -/
theorem one_direction (h : SatelliteChain p B' θ roots) (hi : ∀ i, x ∈ levelLocus S i)
    (hf : ∃ᶠ i in atTop, 2 < (θ i).den) : (incident x).Subsingleton := by
  intro u hu v hv
  by_contra hn
  obtain ⟨N,hN⟩ := small_digit (dist_pos.mpr hn)
  obtain ⟨_|i,hi',he⟩ := frequently_atTop.mp hf (N+1)
  · omega
  obtain ⟨T⟩ := tower_exists (shifted_chain h S i)
  have hg : towerRoot T 0 ≠ cusp := Root.nontrivial.mp (wake_long (T 0).data.wake)
  have hp : towerRoot S i ≠ cusp := Root.nontrivial.mp (wake_long (S i).data.wake)
  have ht : x ∈ ((towerRoot S i).tune (towerRoot T 0)).locus := by
    rw [tower_product h S i T 0,tower_locus]
    exact hi _
  have hb := incident_branch (deep_of_levels h S hi) hp hg ht (next_pair h T hg he)
  have hm : N ≤ (frame hp).m := by
    have hh := (all_strict h (all_positive h)).id_le (i+1)
    rw [(S i).length,show (S i).m+1 = (towerRoot S i).time from rfl,← (frame hp).length] at hh
    exact (show N ≤ i by omega).trans (Nat.le_of_succ_le_succ hh)
  exact lt_irrefl _ (hN (frame hp).wake hm (hb hu) (hb hv))

/-- The impression covers the whole boundary of the limiting fiber.
This does not require the fiber to have empty interior. -/
theorem single_impression (h : SatelliteChain p B' θ roots) (hi : ∀ i, x ∈ levelLocus S i)
    (hf : ∃ᶠ i in atTop, 2 < (θ i).den) :
    ∃ u, (⋂ i, levelAngles S i) = {u} ∧ incident x = {u} ∧
      frontier (fiber x) = impression u ∧
      Tendsto (fun i => diam (levelLocus S i)) atTop (𝓝 (diam (impression u))) := by
  have hx := deep_of_levels h S hi
  obtain ⟨u,v,hh,hb,_⟩ := boundary_pair hx
  have he : u = v := one_direction h hi hf (by rw [hh]; exact Or.inl rfl)
    (by rw [hh]; exact Or.inr rfl)
  subst v
  rw [union_self] at hb
  simp only [insert_eq_of_mem (mem_singleton u)] at hh
  refine ⟨u,(tower_incident h hi).symm.trans hh,hh,hb,?_⟩
  rw [← hb,← Root.diam_frontier (deep_compact hx)]
  have ht : Tendsto (fun j => (towerRoot S j).time) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun j => ?_) tendsto_id
    change j ≤ (S j).m+1
    rw [← (S j).length]
    exact (Nat.le_succ j).trans ((all_strict h (all_positive h)).id_le _)
  have hc : ∀ᶠ j in atTop, x ∈ (towerRoot S j).locus :=
    Eventually.of_forall fun j => by rw [tower_locus]; exact hi j
  simpa only [tower_locus] using (copies_limit hc ht).2.2


end LeanLibrary.Schleicher
