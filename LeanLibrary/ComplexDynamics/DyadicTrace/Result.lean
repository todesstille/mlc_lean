module

public import LeanLibrary.ComplexDynamics.DyadicTrace.Label

/-! DyadicTrace — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicTrace

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.LeftRay LeanLibrary.SignedTip

open LeanLibrary.RayWindow

structure Access (n : ℕ) (H : ℂ → ℂ) (w u : ℂ) : Prop where
  unit : ‖u‖ = 1
  depth : squareIter n u = -1
  lands : ParameterLands u (H w)
  dynamic : landsAt (H w) u (H w)
  confined : Trace n u (H w) ⊆ H '' RayWindow.core
  terminal : ∃ z ∈ RayWindow.core, 4 ≤ ‖z‖^2 ∧ H z = parameterRay u (LeftRay.height n)

theorem access (hk : IsCompact K) (hi : RayWindow.window ⊆ interior K) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P}, Sheet n B K P →
      ∃ w ∈ K, ∃ u,
        let H := OuterBridge.plane n ∘ P
        Access n H w u ∧ Companion (angle n (P w)) n ∧ Landing (angle n (P tip)) n ∧
        c ≤ (n:ℝ)^4*dist (H w) (H tip) ∧ (n:ℝ)^4*dist (H w) (H tip) ≤ C := by
  obtain ⟨c,hc,C,hC,h⟩ := labelled hB hi
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [h,ray_capture B,accurate_angles B] with n hn hm ha
  intro P hp
  obtain ⟨w,hw,u,hu,he,hl,hd,hf,hg,h₁,h₂⟩ := hn hp
  obtain ⟨hs,z,hz,_,hz'⟩ := hm hk hi hp hu he hl (mem_image_of_mem _ hw)
  refine ⟨w,hw,u,⟨hu,he,hl,hd,hs,z,hz,?_,hz'⟩,hf,hg,h₁,h₂⟩
  have hv := interior_subset (hi (Or.inl (Or.inl hz)))
  have ht := ha _ (hp.small z hv)
  apply terminal_size ht
  rw [← image_eq hp hv]
  exact at_height hu he hz'.symm ht.1

theorem marked_access :
    ∃ K : Set ℂ, IsCompact K ∧ RayWindow.window ⊆ interior K ∧ K ⊆ X ∧
    ∃ B > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ P w u, Sheet n B K P ∧ w ∈ K ∧
        let H := OuterBridge.plane n ∘ P
        Access n H w u ∧ Companion (angle n (P w)) n ∧ Landing (angle n (P tip)) n ∧
        c ≤ (n:ℝ)^4*dist (H w) (H tip) ∧ (n:ℝ)^4*dist (H w) (H tip) ≤ C := by
  obtain ⟨K,hk,hi,hx⟩ := exists_compact_between compact_window open_X window_mem
  have hu : axis centerMark ∈ K := interior_subset (hi (Or.inr
    (Or.inl (Or.inl (mem_image_of_mem axis marked.1)))))
  obtain ⟨B,hB,h⟩ := sheets hk hx hu
  obtain ⟨c,hc,C,hC,hh⟩ := access hk hi hB
  refine ⟨K,hk,hi,hx,B,hB,c,hc,C,hC,?_⟩
  filter_upwards [h,hh] with n hn hm
  obtain ⟨P,hP⟩ := hn
  obtain ⟨w,hw,u,he⟩ := hm hP
  exact ⟨P,w,u,hP,hw,he⟩

end LeanLibrary.DyadicTrace
