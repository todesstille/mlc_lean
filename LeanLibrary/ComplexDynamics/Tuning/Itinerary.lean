module

public import LeanLibrary.ComplexDynamics.Tuning.AddressTuning

/-! Recovering a finite satellite itinerary from its last component. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

variable {p' : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ' : ℕ → ℚ} {roots' : ℕ → ℂ}
  {i' j' : ℕ} {S' : ∀ i, LevelSector p' B' θ' roots' i}

theorem chain_component (h : SatelliteChain p B θ roots) (j : ℕ) :
    IsComponent (p j) (B j) := by
  apply (component_iff (locus_eq _)).mp
  cases j with
  | zero => exact h.initial
  | succ j => rw [h.periods]; exact (h.attaches j).1

theorem chart_root (h : SatelliteChain p B θ roots) (hF : DiskChart (p (i+1)) (B (i+1)) F) :
    F 1 = roots i := by
  have ht := (all_strict h (all_positive h)) (Nat.lt_succ_self i)
  obtain ⟨_,_,_,_,g,_,_,_,_,_,hg,_,_,_,_,_,he,_⟩ :=
    contact_of_intersection (chain_component h i) (chain_component h (i+1))
      ht (h.attaches i).2.1
  exact (chart_germ hF hg (by simp [closedDisk] : (1:ℂ) ∈ closedDisk)).eq_of_nhds.trans he

theorem recover_parent (h : SatelliteChain p B θ roots) (h' : SatelliteChain p' B' θ' roots')
    (hp : p (i+1) = p' (i'+1)) (hb : B (i+1) = B' (i'+1)) :
    p i = p' i' ∧ B i = B' i' ∧ rotation (θ i) = rotation (θ' i') := by
  obtain ⟨F,hF⟩ := uniformization_closed (chain_component h (i+1))
  have hr := chart_root h hF
  rw [hp,hb] at hF
  have he := hr.symm.trans (chart_root h' hF)
  obtain ⟨hx,hz⟩ := (h.attaches i).2
  obtain ⟨hy,hw⟩ := (h'.attaches i').2
  rw [he] at hx hz
  have ht (a : ℚ) : rotation a ∈ closedDisk := by
    have hu := (angle_order a).norm'_eq_one (Rat.den_pos _).ne'
    simp [closedDisk,hu]
  obtain ⟨hn,ha⟩ := unique_label (all_positive h i) (all_positive h' i') (ht _) (ht _)
    ((cycle_iff (all_positive h i)).mp hz) ((cycle_iff (all_positive h' i')).mp hw)
  have hc := chain_component h i
  rw [hn] at hc
  exact ⟨hn,same_child hc (chain_component h' i') hx.1 hy.1,ha⟩

/-- Equality is tested on rotations, so different rational
representatives of one angle give the same result. -/
theorem recover_itinerary (h : SatelliteChain p B θ roots) (h' : SatelliteChain p' B' θ' roots')
    (h0 : p 0 = p' 0) (hp : p i = p' i') (hb : B i = B' i') :
    i = i' ∧ ∀ l < i, rotation (θ l) = rotation (θ' l) := by
  induction i generalizing i' with
  | zero => exact ⟨(all_strict h' (all_positive h')).injective (h0.symm.trans hp),
      fun _ hl => by omega⟩
  | succ i ih =>
    cases i' with
    | zero => exact ((Nat.succ_ne_zero i)
        ((all_strict h (all_positive h)).injective (hp.trans h0.symm))).elim
    | succ i' =>
      obtain ⟨hn,hc,ha⟩ := recover_parent h h' hp hb
      obtain ⟨rfl,he⟩ := ih hn hc
      refine ⟨rfl,fun l hl => ?_⟩
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl | hl
      · exact ha
      · exact he l hl

theorem replay_itinerary (h : SatelliteChain p B θ roots) (h' : SatelliteChain p' B' θ' roots')
    (h0 : p 0 = p' 0) (hb : B 0 = B' 0)
    (ha : ∀ l < i, rotation (θ l) = rotation (θ' l)) :
    p i = p' i ∧ B i = B' i := by
  induction i with
  | zero => exact ⟨h0,hb⟩
  | succ i ih =>
    obtain ⟨hn,hc⟩ := ih (fun l hl => ha l (by omega))
    have he := ha i (by omega)
    have hq := angle_order (θ i)
    rw [he] at hq
    have hd := hq.unique (angle_order (θ' i))
    have hu := rational_step (all_positive h i) (h.large i)
      ((component_iff (locus_eq _)).mpr (chain_component h i))
    have hs := h'.attaches i
    rw [← hn,← hc,← hd] at hs
    have hs' : Step (p i) (θ i).den (B i) (θ i) (B' (i+1),roots' i) := by
      unfold Step IsSatelliteRoot
      rw [he]
      exact hs
    exact ⟨by rw [h.periods,h'.periods,hn,hd],
      congrArg Prod.fst (hu.unique (h.attaches i) hs')⟩

theorem original_tail (h : SatelliteChain p B θ roots) (i : ℕ) :
    SatelliteChain (fun k => p (i+k+1)) (fun k => B (i+k+1))
      (fun k => θ (i+k+1)) (fun k => roots (i+k+1)) :=
  ⟨all_positive h _,(component_iff (locus_eq _)).mpr (chain_component h (i+1)),
    fun _ => h.large _,fun _ => h.periods _,fun _ => h.attaches _⟩

/-- Two arbitrary continuations after the same seed. Equality of the
final marked component (period and set) is reflected as well as preserved
by removal of the seed. No compatibility of the sector choices is required. -/
theorem branches_iff (h : SatelliteChain p B θ roots) (h' : SatelliteChain p' B' θ' roots')
    (S : ∀ i, LevelSector p B θ roots i) (S' : ∀ i, LevelSector p' B' θ' roots' i)
    (h0 : p (i+1) = p' (i'+1)) (hb : B (i+1) = B' (i'+1))
    (hj : i ≤ j) (hj' : i' ≤ j') :
    (p (j+1) = p' (j'+1) ∧ B (j+1) = B' (j'+1)) ↔
    (reducedPeriod p i j = reducedPeriod p' i' j' ∧
      levelMap S i '' B (j+1) = levelMap S' i' '' B' (j'+1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le hj'
  have hu : reducedPeriod p i (i+0) = reducedPeriod p' i' (i'+0) :=
    (Nat.div_self (all_positive h (i+1))).trans (Nat.div_self (all_positive h' (i'+1))).symm
  have ha := (starting_image S i).trans (starting_image S' i').symm
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨rfl,he⟩ := recover_itinerary (original_tail h i) (original_tail h' i') (i:=l)
      (i':=l') h0 hp hc
    exact replay_itinerary (shifted_chain h S i) (shifted_chain h' S' i') (i:=l) hu ha he
  · rintro ⟨hp,hc⟩
    obtain ⟨rfl,he⟩ := recover_itinerary (shifted_chain h S i) (shifted_chain h' S' i') (i:=l)
      (i':=l') hu hp hc
    exact replay_itinerary (original_tail h i) (original_tail h' i') (i:=l) h0 hb he

end LeanLibrary.Tuning
