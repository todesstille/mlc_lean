module

public import LeanLibrary.ComplexDynamics.Tuning.Shift

/-! Successive straightenings and a single longer straightening on a satellite address. -/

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

variable {k l : ℕ}

theorem address_unique {p' : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ' : ℕ → ℚ} {roots' : ℕ → ℂ}
    (h : SatelliteChain p B θ roots) (h' : SatelliteChain p' B' θ' roots')
    (hp : p 0 = p' 0) (hb : B 0 = B' 0) (ha : ∀ i, θ i = θ' i) (l : ℕ) :
    p l = p' l ∧ B l = B' l := by
  induction l with
  | zero => exact ⟨hp,hb⟩
  | succ l ih =>
    have hc : IsHypComponent (p l) (B l) := by
      cases l with
      | zero => exact h.initial
      | succ l => rw [h.periods]; exact (h.attaches l).1
    have hu := rational_step (all_positive h l) (h.large l) hc
    have hs := h'.attaches l
    rw [← ih.1,← ih.2,← ha l] at hs
    exact ⟨by rw [h.periods,h'.periods,ih.1,ha l],
      congrArg Prod.fst (hu.unique (h.attaches l) hs)⟩

theorem successive_images (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (T : ShiftSectors S i) (k l : ℕ) :
    reducedPeriod (fun n => reducedPeriod p i (i+n)) k (k+l) =
      reducedPeriod p (i+k+1) (i+k+1+l) ∧
    levelMap T k '' (levelMap S i '' B (i+(k+l+1)+1)) =
      levelMap S (i+k+1) '' B (i+k+1+l+1) := by
  have hs := shifted_chain h S i
  apply address_unique (shifted_chain hs T k) (shifted_chain h S (i+k+1)) _ _ _ l
  · exact (Nat.div_self (all_positive hs (k+1))).trans
      (Nat.div_self (all_positive h (i+k+1+1))).symm
  · exact (starting_image T k).trans (starting_image S (i+k+1)).symm
  · intro j
    congr 1
    omega

/-- The order matters. First straighten at level i. In the resulting
chain straighten at level k. The answer agrees with direct straightening
at level i+k+1, on each closed descendant, including the joint roots. -/
theorem successive_component (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (T : ShiftSectors S i) (k l : ℕ) :
    EqOn (levelMap T k ∘ levelMap S i) (levelMap S (i+k+1))
      (closure (B (i+k+1+l+1))) := by
  have hs := shifted_chain h S i
  have hidx : i+(k+l+1) = i+k+1+l := by omega
  obtain ⟨hp,hb⟩ := successive_images h S T k l
  obtain ⟨F,hF,h1⟩ := rooted_chart (S (i+k+1+l)).data.root
  obtain ⟨G,hG,h2⟩ := rooted_chart (T (k+l)).data.root
  have hg : DiskChart (reducedPeriod p i (i+k+1+l)) (levelMap S i '' B (i+k+1+l+1)) G := by
    rw [← hidx]
    rw [← (T (k+l)).length] at hG
    exact hG
  have hfg := (component_image h S (show i ≤ i+k+1+l by omega)).2.2 F G hF h1 hg
  obtain ⟨hc,_,he⟩ := component_image h S (Nat.le_add_right (i+k+1) l)
  obtain ⟨g,hg⟩ := uniformization_closed hc
  have hg' : DiskChart (reducedPeriod (fun n => reducedPeriod p i (i+n)) k (k+l))
      (levelMap T k '' (levelMap S i '' B (i+(k+l+1)+1))) g := by
    rw [hp,hb]
    exact hg
  have hgg := (component_image hs T (Nat.le_add_right k l)).2.2 G g hG h2 hg'
  rw [← (chart_image hF).2.1]
  rintro _ ⟨t,ht,rfl⟩
  exact (congrArg (levelMap T k) (hfg ht)).trans ((hgg ht).trans (he F g hF h1 hg ht).symm)

end LeanLibrary.Tuning
