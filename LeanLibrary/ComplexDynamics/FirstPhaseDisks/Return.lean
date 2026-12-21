module

public import LeanLibrary.ComplexDynamics.OrientedRayDisk.Result

/-! Part I §4. Both excluded disks on the actual first-level restriction. -/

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

/-- Both spatial disks in the original coordinates. -/
def excluded (α : ℚ) (z : ℂ) := {w : ℂ | w ∈ inside α z deep ∨ -w ∈ inside α z deep}

theorem even_iterate (c w : ℂ) (hi : 0 < i) :
    (quadraticMap c)^[i] (-w) = (quadraticMap c)^[i] w := by
  cases i with
  | zero => omega
  | succ i => simp only [iterate_succ_apply,quadraticMap,neg_sq]

theorem retained (h : Geometry (beta α z) (face α c) n Q)
    (hw : w ∈ excluded α z) (hi : 0 < i) (hj : i ≤ n+1) :
    (quadraticMap c)^[i] w ∈ inside α z border := by
  rcases hw with he | he
  · exact stay h he hj
  rw [← even_iterate c w hi]
  exact stay h he hj

theorem returns (hw : w ∈ phases c (m+1) U) :
    ∃ i : ℕ, 0 < i ∧ i ≤ m+1 ∧ (quadraticMap c)^[i] w ∈ trapped c (m+1) U := by
  obtain ⟨j,hj,v,hv,rfl⟩ := hw
  refine ⟨m+1-j,by omega,by omega,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel hj.le]
  exact (trapped_shift.mp hv).2

/-- Only the characteristic sector is used. Even the phase at time zero
is followed to its next full return, so all times tested are positive. -/
theorem avoids (h : Geometry (beta α z) (face α c) (m+1:ℕ) Q) (hm : 3 ≤ m+1)
    (k : ClosedReturn c (seriesAt c) z x y m U q) :
    Disjoint (excluded α z) (phases c (m+1) U) := by
  rw [disjoint_left]
  intro w hw hv
  obtain ⟨i,hi,hj,he⟩ := returns hv
  have hh := within h hm k (retained h hw hi (by omega)) he
  have hf := phase_closed_side (trapped_inside (c := c) (p := m+1)) (OrbitCut.base_sector k.gap).2
    (sector_disjoint _ _ _ _) (intermediate_image k (i := 1) (by omega) (by omega))
  apply disjoint_left.mp hf (hh (retained h hw (i := i+1) (by omega) (by omega)))
  exact ⟨_,he,(iterate_succ_apply' ..).symm⟩

end LeanLibrary.FirstPhaseDisks
