module

public import LeanLibrary.ComplexDynamics.FirstPhaseDisks.Return

/-! FirstPhaseDisks — Marks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstPhaseDisks

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

open LeanLibrary.SignedPhaseGeometry

open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.BottcherUniqueness LeanLibrary.DiskRadical LeanLibrary.CharacteristicGap
open LeanLibrary.SectorFrontier LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn
open LeanLibrary.PrimarySectorTheorem
variable {G : ℂ → ℂ} {s l : ℝ} {U : Set ℂ} {q : ℂ}

open LeanLibrary.OrientedRayDisk

open LeanLibrary.PhaseNeighborhoods LeanLibrary.IntermediateImages LeanLibrary.SectorComponents
open LeanLibrary.PrimaryPhaseExclusion

/-- Includes the last vertex at the root of its own copy. -/
theorem child {p : ℕ → ℕ} {S : ∀ i, LevelSector p H θ r i}
    (h : SatelliteChain p H θ r) (hc : c ∈ levelLocus S (i+1)) :
    (S (i+1)).f c ∈ valueSet S i c := by
  obtain ⟨hl,hn⟩ := earlier_level h hc (Nat.lt_succ_self _)
  obtain ⟨_,q,U,D,V,g,_⟩ := little_data hl hn
  have hd := copy_inside S _ hc
  have hv := child_vertex h S hd g.marked
  have he : IsFixedPt ((quadraticMap c)^[(S i).m+1]) ((S (i+1)).f c) := by
    rw [← next_period S hd]
    exact iterate_minimalPeriod
  rw [value_eq g]
  refine ⟨(Tuning.finite_mark_divides hc).1,fun j => ?_⟩
  rw [(he.iterate j).eq]
  exact subset_closure hv

theorem on_first {p : ℕ → ℕ} {S : ∀ i, LevelSector p H θ r i}
    (h : SatelliteChain p H θ r) (hc : c ∈ levelLocus S j)
    (hi : 1 ≤ i) (hj : i ≤ j) :
    (S i).f c ∈ valueSet S 0 c := by
  cases i with
  | zero => omega
  | succ i =>
    have he := level_nesting h S hj hc
    obtain ⟨hl,hn⟩ := earlier_level h he (Nat.lt_succ_self _)
    exact image_mono (little_nesting h hl hn (Nat.zero_le i)) (child h he)

def orbitClosure (c z : ℂ) := closure (range fun n : ℕ => (quadraticMap c)^[n] z)

def allPhases {p : ℕ → ℕ} (S : ∀ i, LevelSector p H θ r i) (c : ℂ) :=
  {z : ℂ | ∃ i < p 1, z ∈ phaseImage c (valueSet S 0 c) i}

theorem included {p : ℕ → ℕ} {S : ∀ i, LevelSector p H θ r i}
    (h : SatelliteChain p H θ r) (hc : c ∈ levelLocus S j) (hj : 1 ≤ j) :
    orbitClosure c c ⊆ allPhases S c ∧
    ∀ i ≤ j, orbitClosure c ((S i).f c) ⊆ allPhases S c := by
  obtain ⟨hl,hn⟩ := earlier_level h hc (show 0 < j from hj)
  obtain ⟨_,q,U,D,V,g,ht⟩ := little_data hl hn
  have he : allPhases S c = phases c ((S 0).m+1) U := by
    unfold allPhases phases
    rw [value_eq g,show p 1 = _ from (S 0).length]
  rw [he]
  refine ⟨closure_orbit ⟨0,Nat.succ_pos _,_,ht,rfl⟩,?_⟩
  intro i hi
  have hh : (S i).f c ∈ trapped c ((S 0).m+1) U := by
    rcases Nat.eq_zero_or_pos i with hi'|hi'
    · subst i; exact (PhaseCoincidence.trapped_cycle g.piece).vertex
    rw [← value_eq g];exact on_first h hc hi' hi
  exact closure_orbit ⟨0,Nat.succ_pos _,_,hh,rfl⟩

end LeanLibrary.FirstPhaseDisks
