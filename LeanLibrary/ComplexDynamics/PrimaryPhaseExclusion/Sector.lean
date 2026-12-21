module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseExclusion.Edges

/-! PrimaryPhaseExclusion — Sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryPhaseExclusion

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

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

open LeanLibrary.ZeroRayBarrier

variable {p : ℕ} {c : ℂ}

open LeanLibrary.PeriodicRayExit

open LeanLibrary.PeriodicDiskAvoidance

open LeanLibrary.UnitFractionSectors LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks
open LeanLibrary.CanonicalRays LeanLibrary.MarkedPrimaryLimb LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SatellitePhases LeanLibrary.TrappedReturn LeanLibrary.ClosedReturnMap
open LeanLibrary.SectorPartition LeanLibrary.CyclicSectors LeanLibrary.PhaseNeighborhoods
variable {rev : Bool} {H U : Set ℂ} {j : ℕ} {q : ℂ}

def phases (c : ℂ) (p : ℕ) (U : Set ℂ) :=
  {z : ℂ | ∃ i < p, z ∈ phaseImage c (trapped c p U) i}

theorem successor (hi : i < p) (hz : z ∈ phaseImage c (trapped c p U) i) :
    ∃ j < p, (1 < p → j ≠ i) ∧ quadraticMap c z ∈ phaseImage c (trapped c p U) j := by
  obtain ⟨x,hx,rfl⟩ := hz
  by_cases hk : i+1 < p
  · exact ⟨i+1,hk,by omega,_,hx,iterate_succ_apply' ..⟩
  have he : quadraticMap c ((quadraticMap c)^[i] x) ∈ phaseImage c (trapped c p U) 0 :=
    ⟨(quadraticMap c)^[p] x,(trapped_shift.mp hx).2,by
      rw [iterate_zero_apply,show p=i+1 by omega,iterate_succ_apply']⟩
  exact ⟨0,by omega,by omega,he⟩

theorem maps (hz : z ∈ phases c p U) : quadraticMap c z ∈ phases c p U := by
  obtain ⟨i,hi,hx⟩ := hz
  obtain ⟨j,hj,h⟩ := successor hi hx
  exact ⟨j,hj,h.2⟩

theorem confined (h : Portrait a p rev H σ b C t K)
    (hl : 0 < L) (ho : outer b C t K ≤ L)
    (hi : i < p) (hz : z ∈ region a σ L) (he : z ∈ closure (primarySector p rev (param a) i)) :
    region a σ L ⊆ primarySector p rev (param a) i := by
  have hg := (primary_sector_geometry h.period h.limb h.side i hi).2.1
  have hh : closure (primarySector p rev (param a) i) ∩ region a σ L ⊆
      primarySector p rev (param a) i := by
    rintro w ⟨hw,hd⟩
    by_contra hn
    have hm : w ∈ frontier (primarySector p rev (param a) i) := by
      rw [frontier,hg.interior_eq]; exact ⟨hw,hn⟩
    exact disjoint_left.mp (h.frontier hi) (region_mono h.data.win.shape.pos ho hd) hm
  exact (QuadrantDisks.convex h.data.win.shape hl).isPreconnected.subset_of_closure_inter_subset
    hg ⟨z,hz,hh ⟨he,hz⟩⟩ hh

theorem cannot_follow (h : Portrait a p rev H σ b C t K)
    (k : PrimaryReturn p rev (param a) U q) (hl : 0 < L) (ho : outer b C t K ≤ L)
    (hz : z ∈ region a σ L) (hw : step a z ∈ region a σ L) :
    z ∉ phases (param a) p U := by
  rintro ⟨i,hi,hx⟩
  have hh := primary_phases_closed h.period h.limb h.side k
  have hm := confined h hl ho hi hz (hh i hi hx) hw
  obtain ⟨j,hj,hg⟩ := successor hi hx
  obtain ⟨hne,he⟩ := hg
  have hb := filled_distinct_phases (primary_cycle h.period h.limb h.side).toSectorFan
      hj hi (hne h.period) (phase_filled _ _ _ _ he) (hh j hj he) (subset_closure hm)
  have hu : step a z = _ := hb
  rw [hu] at hw
  exact h.upper.not_ge hw.1.le

end LeanLibrary.PrimaryPhaseExclusion
