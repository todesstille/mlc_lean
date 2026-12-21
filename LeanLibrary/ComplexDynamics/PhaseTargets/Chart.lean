module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Result

/-! Realizing moving targets on a compact repelling set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseTargets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- The inverse phase chart, bounded on a compact neighborhood. -/
structure Chart (P : ℂ → ℂ) (S : Set ℂ) (B : ℝ) (N : ℕ) : Prop where
  pos : 0 < B
  regular : AnalyticOnNhd ℂ P S
  injective : InjOn P S
  bounded : ∀ u ∈ S, ‖P u‖ ≤ B
  hits : ∀ u ∈ S, orbit Qzero (angle N (P u)) N = u^2

theorem charts (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ S : Set ℂ, IsOpen S ∧ K ⊆ S ∧ S ⊆ X ∧
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P, Chart P S B N := by
  obtain ⟨L,hl,hk',hi'⟩ := exists_compact_between hk open_X hi
  obtain ⟨B,hB,h⟩ := inverse_phase hl hi'
  refine ⟨interior L,isOpen_interior,hk',interior_subset.trans hi',B,hB,?_⟩
  filter_upwards [h] with N hn
  obtain ⟨P,_,hp,hi'',he⟩ := hn
  exact ⟨P,hB,hp,hi''.mono interior_subset,fun _ hu => (he _ (interior_subset hu)).1,
    fun _ hu => (he _ (interior_subset hu)).2⟩

/-- Only holomorphic dependence on the phase is required for continuous paths. -/
structure Admissible (F : ℂ → ℂ → ℂ) (K S : Set ℂ) (B : ℝ) : Prop where
  maps : ∀ u ∈ K, MapsTo (F u) (closedBall 0 (4*B)) S
  phase : ∀ u ∈ K, AnalyticOnNhd ℂ (F u) (closedBall 0 (4*B))
  continuous : ContinuousOn (uncurry F) (K ×ˢ closedBall 0 (4*B))

theorem Chart.contract (h : Chart P S B N) (ha : Admissible F K S B) (hu : u ∈ K) :
    Small (P ∘ F u) 0 (2*B) := by
  have hb := h.pos
  refine ⟨by positivity,?_,?_⟩
  · rw [show 2*(2*B) = 4*B by ring]
    exact h.regular.comp (ha.phase _ hu) (ha.maps _ hu)
  intro z hz
  rw [show 2*(2*B) = 4*B by ring] at hz
  rw [dist_zero_right,show 2*B/2 = B by ring]
  exact h.bounded _ (ha.maps _ hu hz)

end LeanLibrary.PhaseTargets
