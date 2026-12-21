module

public import LeanLibrary.ComplexDynamics.OrientedRayDisk.Edges

/-! OrientedRayDisk — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedRayDisk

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

def border : ℝ := max cut 34
def deep : ℝ := border + buffer 34 6

theorem stay (h : Geometry (beta α z) (face α c) n Q)
    (hw : w ∈ inside α z deep) (hi : i ≤ n+1) :
    (quadraticMap c)^[i] w ∈ inside α z border := by
  have g := h.actual.win
  have hl : 34 ≤ border := le_max_right ..
  have he : step (beta α z) = quadraticMap (face α c) := by rw [step,h.parameter]
  rw [inside,mem_preimage,face_iterate,← he]
  apply persist g.shape hw (by linarith) g.high hl
  have hh : (i:ℝ) ≤ n+1 := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonneg_right hh g.shape.pos.le,h.size.upper,g.shape.small]

theorem within (h : Geometry (beta α z) (face α c) (m+1:ℕ) Q) (hm : 3 ≤ m+1)
    (k : ClosedReturn c (seriesAt c) z x y m U q)
    (hw : w ∈ inside α z border) (hv : w ∈ trapped c (m+1) U) :
    inside α z border ⊆ characteristicSector (seriesAt c) z x y := by
  have hl : 34 ≤ border := le_max_right ..
  have ho := (OrbitCut.base_sector k.gap).2
  have he : closure (characteristicSector (seriesAt c) z x y) ∩ inside α z border ⊆
      characteristicSector (seriesAt c) z x y := by
    rintro v ⟨hc,hi⟩
    by_contra hn
    have hu : v ∈ inside α z cut :=
      PeriodicDiskAvoidance.region_mono h.actual.win.shape.pos (le_max_left ..) hi
    apply disjoint_left.mp (frontier_free h hm k.gap) hu
    rw [frontier,ho.interior_eq]
    exact ⟨hc,hn⟩
  exact (connected h (show 0 < border by linarith)).subset_of_closure_inter_subset ho
    ⟨w,hw,he ⟨ClosedPullback.trapped_in_target k hv,hw⟩⟩ he

end LeanLibrary.OrientedRayDisk
