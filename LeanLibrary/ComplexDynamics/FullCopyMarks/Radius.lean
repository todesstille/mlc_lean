module

public import LeanLibrary.ComplexDynamics.FullCopyMarks.Locus

/-! FullCopyMarks — Radius. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullCopyMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

/-- Indexing convention. The copy of length j+1 is levelLocus S j,
and its last dividing mark has absolute label j, the period p j. -/
def radius (S : ∀ i, LevelSector p H θ r i) (i j : ℕ) :=
  sSup ((fun c => ‖log (levelMultiplier S i c)‖) '' levelLocus S j)

theorem multiplier_ne (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) : levelMultiplier S i z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (multiplier_range h hij hz).2)

theorem log_ne (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) : log (levelMultiplier S i z) ≠ 0 := by
  intro he
  apply (multiplier_range h hij hz).1
  rw [← exp_log (multiplier_ne h hij hz),he,exp_zero]

theorem greatest (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hij : i ≤ j) :
    IsGreatest ((fun c => ‖log (levelMultiplier S i c)‖) '' levelLocus S j) (radius S i j) := by
  have hc : ContinuousOn (fun c => ‖log (levelMultiplier S i c)‖) (levelLocus S j) := by
    intro c hx
    exact ((continuous_radius (multiplier_ne h hij hx)).comp
      (analytic_multiplier h hij c hx).continuousAt).continuousWithinAt
  exact ((copy_compact S j).image_of_continuousOn hc).isGreatest_sSup
    ((copy_connected S j).nonempty.image _)

theorem point_le (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) :
    ‖log (levelMultiplier S i z)‖ ≤ radius S i j :=
  (greatest h S hij).2 ⟨_,hz,rfl⟩

theorem radius_pos (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hij : i ≤ j) : 0 < radius S i j :=
  (norm_pos_iff.mpr (log_ne h hij (copy_mem S j))).trans_le (point_le h hij (copy_mem S j))

theorem radius_decreases {k : ℕ} (h : SatelliteChain p H θ r)
    (S : ∀ i, LevelSector p H θ r i) (hij : i ≤ j) (hjk : j ≤ k) :
    radius S i k ≤ radius S i j := by
  obtain ⟨x,hx,he⟩ := (greatest h S (hij.trans hjk)).1
  exact he ▸ point_le h hij (level_nesting h S hjk hx)

/-- The supremum is equally the maximum of the minimum over all lifts. -/
theorem radius_iff {d : ℝ} (h : SatelliteChain p H θ r) (hij : i ≤ j) :
    radius S i j ≤ d ↔ ∀ x ∈ levelLocus S j,
      ∃ L, exp L = levelMultiplier S i x ∧ ‖L‖ ≤ d := by
  constructor
  · intro hb x hx
    exact ⟨_,exp_log (multiplier_ne h hij hx),(point_le h hij hx).trans hb⟩
  intro hb
  obtain ⟨x,hx,he⟩ := (greatest h S hij).1
  obtain ⟨L,hl,hu⟩ := hb x hx
  dsimp only at he
  rw [← he,← hl]
  exact (minimal L).trans hu

theorem small_analytic (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hb : radius S i j ≤ 1) :
    AnalyticOnNhd ℂ (fun c => log (levelMultiplier S i c)) (levelLocus S j) := by
  intro c hc
  apply (analytic_multiplier h hij c hc).clog
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_,multiplier_ne h hij hc⟩
  have hx := ((abs_im_le_norm _).trans (point_le h hij hc)).trans hb
  rw [log_im] at hx
  exact ((le_abs_self _).trans hx |>.trans_lt (by linarith [Real.pi_gt_three])).ne

theorem reading {C d : ℝ} (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hb : radius S i j ≤ d → ∀ c ∈ levelLocus S j,
      (log (levelMultiplier S i c)).re ≤ C*‖log (levelMultiplier S i c)‖^2) :
    Reading (levelLocus S j) (levelMultiplier S i) C d (radius S i j) :=
  ⟨greatest h S hij,hb⟩

end LeanLibrary.FullCopyMarks
