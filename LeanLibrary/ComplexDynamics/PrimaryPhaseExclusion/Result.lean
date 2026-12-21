module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseExclusion.Sector

/-! PrimaryPhaseExclusion — Result. -/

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

theorem compact (c : ℂ) (p : ℕ) (U : Set ℂ) : IsCompact (phases c p U) := by
  have he : phases c p U = ⋃ i : Fin p, phaseImage c (trapped c p U) i := by
    ext z
    constructor
    · rintro ⟨i,hi,hz⟩
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨i,i.2,hi⟩
  rw [he]
  have hc : Continuous (quadraticMap c) := by unfold quadraticMap; fun_prop
  exact isCompact_iUnion (fun i => (trapped_compact c p U).image (hc.iterate i))

theorem closure_orbit (hz : z ∈ phases c p U) :
    closure (range fun n : ℕ => (quadraticMap c)^[n] z) ⊆ phases c p U := by
  refine closure_minimal ?_ (compact ..).isClosed
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => exact hz
  | succ n ih => dsimp only; rw [iterate_succ_apply'];exact maps ih

def level (b C t K : ℝ) := max (max 32 C) (outer b C t K)
def height (b C t K : ℝ) := level b C t K + buffer C 1
def pair (a : ℂ) (σ L : ℝ) := {z | z ∈ region a σ L ∨ -z ∈ region a σ L}

/-- Simultaneous avoidance for both signs of the spatial coordinate.
The two tests use the same phase exclusion after zero and one iterate. -/
theorem exclusion (h : Portrait a p rev H σ b C t K)
    (k : PrimaryReturn p rev (param a) U q) :
    Disjoint (pair a σ (height b C t K)) (phases (param a) p U) := by
  have g := h.data.win.shape
  have hl : 32 ≤ level b C t K := le_trans (le_max_left ..) (le_max_left ..)
  have hc : C ≤ level b C t K := le_trans (le_max_right ..) (le_max_left ..)
  have ho : outer b C t K ≤ level b C t K := le_max_right ..
  have hd {w : ℂ} (hw : w ∈ region a σ (height b C t K)) (i : ℕ) (hi : i ≤ 2) :
      (step a)^[i] w ∈ region a σ (level b C t K) := by
    apply persist g hw hl h.data.win.high hc
    have hu : (i:ℝ) ≤ 2 := by exact_mod_cast hi
    nlinarith [g.pos,g.small]
  rw [disjoint_left]
  rintro z (hz|hz) hx
  · exact cannot_follow h k (by linarith : 0 < level b C t K) ho (hd hz 0 (by decide))
      (hd hz 1 (by decide)) hx
  have hu : step a (-z) = step a z := by simp [step,quadraticMap]
  have hm : step a (-z) ∈ phases (param a) p U := hu.symm ▸ maps hx
  exact cannot_follow h k (by linarith : 0 < level b C t K) ho (hd hz 1 (by decide))
    (hd hz 2 (by decide)) hm

theorem postcritical (h : Portrait a p rev H σ b C t K)
    (k : PrimaryReturn p rev (param a) U q)
    (hc : param a ∈ trapped (param a) p U) :
    Disjoint (pair a σ (height b C t K))
      (closure (range fun n : ℕ => (step a)^[n] (param a))) :=
  (exclusion h k).mono_right (closure_orbit ⟨0,by have := h.period;omega,_,hc,rfl⟩)

end LeanLibrary.PrimaryPhaseExclusion
