module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentImage

/-! The image chain starts on the main cardioid and retains the exact remaining internal angles. -/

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

open LeanLibrary.CardioidPortrait

theorem starting_image
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    levelMap S i '' B (i+1) = mainCardioid := by
  obtain ⟨F,hF,h1⟩ := rooted_chart (S i).data.root
  have he : EqOn (levelMap S i ∘ F) cardioidParam disk := by
    intro t ht
    have hu : t ∈ closedDisk := ball_subset_closedBall ht
    exact (levelMap_iff (level_capture S i (diskChart_mem hF hu))).mpr
      ((parameter_formula (S i).data.wake (S i).data.root (level_capture S i) hF h1 hu).mpr rfl)
  rw [← (chart_image hF).1,← Set.image_comp,cardioid_image]
  exact image_congr he

theorem reduced_succ (h : SatelliteChain p B θ roots) (hij : i ≤ j) :
    reducedPeriod p i (j+1) = reducedPeriod p i j * (θ (j+1)).den := by
  unfold reducedPeriod
  rw [h.periods (j+1),Nat.mul_comm (p (j+1)),Nat.mul_div_assoc _
    (divides h (Nat.succ_le_succ hij)),Nat.mul_comm]

theorem angle_preserved (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hij : i ≤ j) :
    Step (reducedPeriod p i j) (θ (j+1)).den (levelMap S i '' B (j+1))
      (θ (j+1)) (levelMap S i '' B (j+1+1),levelMap S i (roots (j+1))) := by
  have hs : IsSatelliteRoot ((S j).m+1) (B (j+1)) (B (j+1+1)) (θ (j+1)) (roots (j+1)) :=
    (S j).length ▸ (h.attaches (j+1)).2
  have hp := hij.trans (Nat.le_succ j)
  constructor
  · rw [← reduced_succ h hij]
    exact (component_iff (locus_eq _)).mpr (component_image h S hp).1
  refine ⟨⟨?_,?_⟩,(cycle_iff (reduced_positive h hij)).mpr ?_⟩
  · rw [← (component_image h S hij).2.1]
    exact mem_image_of_mem _ hs.1.1
  · rw [← (component_image h S hp).2.1]
    exact mem_image_of_mem _ hs.1.2
  have ht := h.large (j+1)
  have hu := (angle_order (θ (j+1))).norm'_eq_one (by omega)
  have hn := (angle_order (θ (j+1))).ne_one ht
  have hd : rotation (θ (j+1)) ∈ closedDisk := by simp [closedDisk,hu]
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  have he := (hF.multiplier _ hd hn _ hs.1.1).mp ((cycle_iff (Nat.succ_pos _)).mp hs.2)
  exact he ▸ level_multiplier h hij S hF h1 hd hn

/-- Level zero of the new chain has period one. The first attachment
has angle θ (i+1), and the rest follow without changing any numerators. -/
theorem shifted_chain (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    SatelliteChain (fun k => reducedPeriod p i (i+k))
      (fun k => levelMap S i '' B (i+k+1)) (fun k => θ (i+k+1))
      (fun k => levelMap S i (roots (i+k+1))) :=
  ⟨reduced_positive h le_rfl,(component_iff (locus_eq _)).mpr (component_image h S le_rfl).1,
   fun _ => h.large _,fun _ => reduced_succ h (Nat.le_add_right _ _),
   fun _ => angle_preserved h S (Nat.le_add_right _ _)⟩

abbrev ShiftSectors (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :=
  ∀ k, LevelSector (fun k => reducedPeriod p i (i+k))
    (fun k => levelMap S i '' B (i+k+1)) (fun k => θ (i+k+1))
    (fun k => levelMap S i (roots (i+k+1))) k

end LeanLibrary.Tuning
