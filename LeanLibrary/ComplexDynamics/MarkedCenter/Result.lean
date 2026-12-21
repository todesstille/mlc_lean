module

public import LeanLibrary.ComplexDynamics.MarkedCenter.Gap
public import LeanLibrary.ComplexDynamics.InnerMultiplier.Result

/-! MarkedCenter — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCenter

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

structure Located (n : ℕ) (D : Set ℂ) (r B ε : ℝ) (g : ℂ → ℂ) : Prop where
  attachment : Step 1 (n+1) mainCardioid (entry n) (D,param (root n))
  inside : Inside (n+1) D (root n) g
  continuous : ContinuousOn (phase n g) (patch r)
  injective : InjOn (phase n g) (patch r)
  anchor : phase n g 1 = -1
  evaluate : ∀ w, angle n (phase n g w) = g w
  center : picture n (phase n g 0) = -8/27
  range : ∀ w ∈ patch r, ‖phase n g w‖ ≤ B ∧
    -Real.pi+ε < (phase n g w).im ∧ (phase n g w).im ≤ 0
  cubic : ∀ w ∈ patch r, ∀ v ∈ patch r,
    3*dist (phase n g w) (phase n g v) ≤ (n:ℝ)^3 * dist (param (g w)) (param (g v)) ∧
    (n:ℝ)^3 * dist (param (g w)) (param (g v)) ≤ 42*dist (phase n g w) (phase n g v)

/-- At the specified primary root, the actual center and a full
multiplier disk are accessible from the root without leaving one
bounded phase window, separated uniformly from the mirror line. -/
theorem marked_center (hr : 0 ≤ r) (hs : r < 1) :
    ∃ B > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ D g, Located n D r B ε g := by
  obtain ⟨B,hB,h⟩ := primary_charts hs
  obtain ⟨ε,hε,he⟩ := strip_avoids (B+1)
  refine ⟨B+1,by positivity,ε,hε,?_⟩
  filter_upwards [h,he,eventually_gt_atTop 0,MeridianArc.scale (B+1)] with n hn hm hn' hi
  obtain ⟨D,g,ha,hg,hb⟩ := hn
  obtain ⟨hD,hx,h₀⟩ := locations hn' ha
  obtain ⟨hc,hj,hl,hv⟩ := phase_regular hs h₀ hg (fun w hw => (hb w hw).1)
  have hz (w) (hw : w ∈ patch r) :
      param (angle n (phase n g w)) ∈ RotationSheets.outside := by
    rw [hv]
    rcases in_patch hs hw with hu|rfl
    · exact hD (hg.physical _ hu).1
    rwa [hg.anchor]
  have hu := upper_gap hr hc hl hz (fun _ hw => (hb _ hw).2) hε hm
  have hh (w) (hw : w ∈ patch r) : ‖phase n g w‖ ≤ B+1 := by
    have ht : ‖phase n g w+1‖ ≤ B := (hb _ hw).2
    have hs' := norm_sub_norm_le (phase n g w) (-1)
    rw [sub_neg_eq_add,norm_neg,norm_one] at hs'
    linarith
  refine ⟨D,g,ha,hg,hc,hj,hl,hv,center_value hg,fun w hw => ⟨hh w hw,hu w hw⟩,?_⟩
  intro w hw v hv'
  have hu' := hi _ _ (hh w hw) (hh v hv')
  unfold OuterBridge.plane at hu'
  rwa [hv,hv] at hu'

end LeanLibrary.MarkedCenter
