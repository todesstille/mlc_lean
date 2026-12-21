module

public import LeanLibrary.ComplexDynamics.FirstPhaseDisks.Marks

/-! FirstPhaseDisks — Result. -/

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

structure Free (T : ∀ i, LevelSector (chainPeriod θ) H θ r i) (j : ℕ) (c : ℂ) : Prop where
  shape : Geometry (beta (θ 0) ((T 0).f c)) (face (θ 0) c) (θ 0).den (θ 1).den
  phases : Disjoint (excluded (θ 0) ((T 0).f c)) (allPhases T c)
  orbit : Disjoint (excluded (θ 0) ((T 0).f c)) (orbitClosure c c)
  cycle : ∀ i ≤ j, Disjoint (excluded (θ 0) ((T 0).f c)) (orbitClosure c ((T i).f c))

theorem free (h : FromMain θ (H,r)) (hc : c ∈ levelLocus T j) (hj : 1 ≤ j)
    (hp : 3 ≤ (θ 0).den)
    (hg : Geometry (beta (θ 0) ((T 0).f c)) (face (θ 0) c) (θ 0).den (θ 1).den) :
    Free T j c := by
  obtain ⟨hl,hn⟩ := earlier_level h.2 hc (show 0 < j from hj)
  obtain ⟨_,q,U,D,V,g,ht⟩ := little_data hl hn
  have he : chainPeriod θ 1 = (T 0).m+1 := (T 0).length
  have hh : (θ 0).den = (T 0).m+1 := by
    simpa [chainPeriod] using he
  have hu : Disjoint (excluded (θ 0) ((T 0).f c)) (allPhases T c) := by
    unfold allPhases
    rw [value_eq g,he]
    rw [hh] at hg hp
    exact avoids hg hp g.piece
  obtain ⟨hs,hi⟩ := included h.2 hc hj
  exact ⟨hg,hu,hu.mono_right hs,fun i h₁ => hu.mono_right (hi i h₁)⟩

/-- Part I, disk avoidance. The constants are fixed before the word.
Only two angles have a sign and height constraint. The final marked
cycle is included even at its neutral root. -/
theorem uniform (hs : Start 1) :
    ∃ Q : ℝ, FirstPhaseGeometry.threshold ≤ Q ∧
    ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ},
      FromMain θ (H,r) → Signed θ 1 → High Q θ 1 →
      ∀ T : ∀ i, LevelSector (chainPeriod θ) H θ r i,
        ∀ j ≥ 1, ∀ c ∈ levelLocus T j, Free T j c := by
  obtain ⟨Q,hQ,hg⟩ := signed_geometry hs
  refine ⟨Q,hQ,?_⟩
  intro θ H r h hu hh T j hj c hc
  have hp : (3:ℝ) ≤ (θ 0).den := by
    linarith [FirstPhaseGeometry.large,hh 0 (by decide)]
  exact free h hc hj (by exact_mod_cast hp) (hg h hu hh T j hj c hc)

end LeanLibrary.FirstPhaseDisks
