module

public import LeanLibrary.ComplexDynamics.RayLink.Link

/-! RayLink — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayLink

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

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

/-- The companion and the real parameter ray are joined in a
cubic-size continuum whose only point in M is the companion itself.
The alpha landing lies at quartic distance from this access. -/
theorem dyadic_link :
    ∃ B > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (K : Set ℂ) (P : ℂ → ℂ) (w u : ℂ) (E : Set ℂ), Sheet n B K P ∧ RayWindow.window ⊆ interior K ∧ w ∈ K ∧
      let H := OuterBridge.plane n ∘ P
      Access n H w u ∧ Companion (angle n (P w)) n ∧ Landing (angle n (P tip)) n ∧
      c ≤ (n:ℝ)^4 * dist (H w) (H tip) ∧ (n:ℝ)^4 * dist (H w) (H tip) ≤ C ∧
      IsCompact E ∧ IsPreconnected E ∧ Trace n u (H w) ⊆ E ∧ E ⊆ H '' K ∧
      E ∩ mandelbrotSet = {H w} ∧ (∃ y ∈ E, y.im = 0 ∧ 1/4 < y.re) ∧
      ∀ x ∈ E, ∀ y ∈ E, (n:ℝ)^3 * dist x y ≤ 84*B := by
  obtain ⟨K,_,hi,_,B,hB,c,hc,C,hC,h⟩ := marked_access
  refine ⟨B,hB,c,hc,C,hC,?_⟩
  filter_upwards [h,real_link B,MeridianArc.scale B] with n hn hm hs
  obtain ⟨P,w,u,hP,hw,ha,hf,hg,h₁,h₂⟩ := hn
  obtain ⟨E,hk,hl,ht,hv,he,hx⟩ := hm hi hP ha
  refine ⟨K,P,w,u,E,hP,hi,hw,ha,hf,hg,h₁,h₂,hk,hl,ht,hv,?_,hx,?_⟩
  · exact Set.Subset.antisymm (fun _ hz => mem_singleton_iff.mpr (he _ hz.1 hz.2))
      (singleton_subset_iff.mpr ⟨ht (Or.inl rfl),hf.1⟩)
  intro x hx y hy
  obtain ⟨v,hv',rfl⟩ := hv hx
  obtain ⟨z,hz,rfl⟩ := hv hy
  have ha' := hP.small _ hv'
  have hb' := hP.small _ hz
  apply (hs _ _ ha' hb').2.trans
  rw [dist_eq_norm]
  linarith [norm_sub_le (P v) (P z)]

end LeanLibrary.RayLink
