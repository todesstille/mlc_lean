module

public import LeanLibrary.ComplexDynamics.ReadingPhysicalMarks.Estimates

/-! ReadingPhysicalMarks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReadingPhysicalMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.FirstDiskChord LeanLibrary.RotationSheets LeanLibrary.SchlichtDiskBounds
open LeanLibrary.FixedCopyStart LeanLibrary.MarkContinuation LeanLibrary.ParentLogExpansion
variable {x : ℂ} {α : ℚ}

open LeanLibrary.MultiplierScales

/-- Part I, (2.1) through (2.3), the lower diameter bound and the
centered estimate. No fixed-height or comparison input. -/
theorem uniform :
    ∃ Q R E t : ℝ, 2 ≤ Q ∧ 0 < R ∧ 8 ≤ E ∧ 0 < t ∧ t ≤ 1 ∧
    ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ} {n : ℕ},
      FromMain θ (H,r) → Signed θ n → High Q θ n →
      ∀ S : ∀ i, LevelSector (chainPeriod θ) H θ r i,
        ∃ s, Estimates S n s R E t := by
  obtain ⟨C,_,hb⟩ := RotationTree.setup
  obtain ⟨l,hl⟩ := hb.exists
  obtain ⟨δ,K,e⟩ := hl 0
  have ht := target_pos e.regime.1.pos
  have hh := threshold_limits e
  refine ⟨max K (8/targetR δ),targetR δ,error δ,threshold δ,
    e.large.trans (le_max_left ..),ht,(limits e).2.2,hh.1,hh.2.2,?_⟩
  intro θ H r n h hs hq S
  have hw := signed_blocks (n := n+1) (K := K) θ (fun i hi => hs i (by omega))
    (fun i hi => (le_max_left ..).trans_lt (hq i (by omega)))
  obtain ⟨D,d⟩ := coherent h e hw
  refine ⟨_,construct h d hw e S hs ?_⟩
  intro i hi
  have hp : (0:ℝ) < (θ i).den := by exact_mod_cast (θ i).den_pos
  have hm := (div_lt_iff₀ ht).mp ((le_max_right ..).trans_lt (hq i hi))
  rw [Complex.norm_ratCast,signed_angle (hs i hi),div_le_div_iff₀ hp (by norm_num : (0:ℝ)<8)]
  linarith

variable {R E t B : ℝ} {s : ℕ → ℝ} {T : ∀ i, LevelSector (chainPeriod θ) H θ r i}

theorem Estimates.upper (d : Estimates T n s R E t)
    (h : FromMain θ (H,r)) (hij : i+1 ≤ j) (hj : j ≤ n)
    (hr : radius T (i+1) j ≤ t) (hb : radius T (i+1) j ≤ B) :
    levelLocus T j ⊆ closedBall (r i) (68*s (i+1)*B) ∧
    diam (levelLocus T j) ≤ 136*s (i+1)*B := by
  have hp := d.positive (i+1) (by omega) (by omega)
  have hu : levelLocus T j ⊆ closedBall (r i) (68*s (i+1)*B) := by
    intro x hx
    apply mem_closedBall.mpr
    exact (d.locate i j hij hj hr x hx).1.trans
      (mul_le_mul_of_nonneg_left ((point_le h.2 hij hx).trans hb) (by positivity))
  have hc := (radius_pos h.2 T hij).trans_le hb
  refine ⟨hu,(diam_mono hu isBounded_closedBall).trans ?_⟩
  exact (diam_closedBall (by positivity)).trans_eq (by ring)

end LeanLibrary.ReadingPhysicalMarks
