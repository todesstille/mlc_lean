module

public import LeanLibrary.ComplexDynamics.Tuning.WholeLocus

/-! Removing an arbitrary fixed prefix for the entire satellite loci. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.SatelliteTower
open LeanLibrary.SatelliteNesting LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.HyperbolicComponents LeanLibrary.RationalAttachments
open LeanLibrary.CompactSides LeanLibrary.FiniteCutCore
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ} {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

open LeanLibrary.TowerCriticalVisits

def towerRoot (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) : Root :=
  ⟨roots i,(S i).m+1,(root_portrait (S i).data.wake).1⟩

theorem tower_locus (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    (towerRoot S i).locus = levelLocus S i :=
  (towerRoot S i).locus_eq (S i).data.wake

theorem central_eq_level (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    central S i = levelLocus S i := whole_root_component (S i).data.wake

/-- The factor on the right is the actual shifted chain, including the
prescribed marked rotations. No restriction on the choice of its sectors. -/
theorem tower_product (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) (k : ℕ) :
    (towerRoot S i).tune (towerRoot T k) = towerRoot S (i+k+1) := by
  let j := i+k+1
  have hr : roots j ∈ levelLocus S i := level_nesting h S (show i ≤ j by unfold j; omega)
    (return_locus_compact (S j).data.wake).2.2
  have he : (towerRoot S i).Acts (towerRoot S j).point (towerRoot T k).point :=
    ((towerRoot S i).wake_action (S i).data.wake).mpr (levelMap_spec hr)
  apply Root.point_injective
  apply ((towerRoot S i).frontier_unique (root_enters_frontier (towerRoot T k).parabolic)).unique
  · exact ⟨root_enters_frontier (Root.tune _ _).parabolic,Root.acts_point _ _⟩
  · exact ⟨root_enters_frontier (towerRoot S j).parabolic,he⟩

/-- Full return loci, not just tails of hyperbolic components. -/
theorem level_shrinking_iff (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) :
    Tendsto (fun j => diam (levelLocus S j)) atTop (𝓝 0) ↔
      Tendsto (fun k => diam (levelLocus T k)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat (i+1)]
  simpa only [tower_product h S i T,tower_locus,show ∀ k : ℕ, k+(i+1) = i+k+1 by intros; omega]
    using Root.product_shrinking (l:=atTop) (towerRoot S i) (towerRoot T)

theorem central_shift_iff (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) :
    Tendsto (fun j => diam (central S j)) atTop (𝓝 0) ↔
      Tendsto (fun k => diam (central T k)) atTop (𝓝 0) := by
  simp only [central_eq_level]
  exact level_shrinking_iff h S i T

theorem central_singleton_iff (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) :
    (⋂ j, central S j).Subsingleton ↔
      Tendsto (fun j => diam (central S j)) atTop (𝓝 0) := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg diam_nonneg]
  constructor
  · intro hs ε hε
    obtain ⟨x,hx⟩ := (central_limit h S).2.1.nonempty
    obtain ⟨n,hn⟩ := LeanLibrary.DecreasingContinua.nested_neighborhood (central_nesting h S)
      (central_compact S) (isOpen_ball (x:=x) (ε:=ε/3))
      (by rw [hs.eq_singleton_of_mem hx,singleton_subset_iff]; exact mem_ball_self (by positivity))
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (diam_mono ((central_nesting h S hi).trans hn) isBounded_ball).trans_lt
      ((diam_ball (by positivity)).trans_lt (by linarith))
  intro he
  obtain ⟨x,hx,_⟩ := local_of_small_central h S (fun ε hε => (he ε hε).exists)
  rw [hx]
  exact subsingleton_singleton

theorem central_shift_singleton (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) :
    (⋂ j, central S j).Subsingleton ↔ (⋂ k, central T k).Subsingleton := by
  rw [central_singleton_iff h,central_singleton_iff (shifted_chain h S i)]
  exact central_shift_iff h S i T

/-- Only finite products are tested. The right factors vary freely at
each level, and the same tolerance must hold for all of them at once. -/
theorem root_test (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) :
    (⋂ j, central S j).Subsingleton ↔
      ∀ ε : ℝ, 0 < ε → ∃ j, ∀ Q : Root, dist ((towerRoot S j).tune Q).point (roots j) < ε := by
  have he (j) : (towerRoot S j).locus = central S j := by rw [tower_locus,central_eq_level]
  constructor
  · intro hs ε hε
    obtain ⟨j,hj⟩ := (((central_singleton_iff h S).mp hs).eventually (gt_mem_nhds hε)).exists
    change diam (central S j) < ε at hj
    rw [← he] at hj
    refine ⟨j,fun Q => ?_⟩
    have hh := ((towerRoot S j).products_le diam_nonneg).mp le_rfl Q Root.cusp
    rw [Root.tune_cusp] at hh
    exact hh.trans_lt hj
  intro ht
  apply (central_singleton_iff h S).mpr
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg diam_nonneg]
  intro ε hε
  obtain ⟨j,hj⟩ := ht (ε/3) (by positivity)
  have hh : diam (towerRoot S j).locus ≤ 2*(ε/3) := by
    apply ((towerRoot S j).products_le (by positivity)).mpr
    intro Q R
    rw [two_mul]
    exact (dist_triangle_right _ _ (roots j)).trans (add_le_add (hj Q).le (hj R).le)
  rw [he] at hh
  filter_upwards [eventually_ge_atTop j] with i hi
  exact (diam_mono (central_nesting h S hi) (central_compact S j).isBounded).trans_lt
    (hh.trans_lt (by linarith))

theorem local_of_root_test (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ Q : Root, dist ((towerRoot S j).tune Q).point (roots j) < ε) :
    ∃ c, (⋂ j, levelLocus S j) = {c} ∧ ConnectedAtPoint mandelbrotSet c := by
  have hh := (central_singleton_iff h S).mp ((root_test h S).mpr ht)
  simpa only [central_eq_level] using local_of_small_central h S
    (fun ε hε => (hh.eventually (gt_mem_nhds hε)).exists)

end LeanLibrary.Tuning
