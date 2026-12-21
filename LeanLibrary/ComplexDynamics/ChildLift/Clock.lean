module

public import LeanLibrary.ComplexDynamics.ChildLift.Bottom

/-! ChildLift — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}

theorem left {z : ℂ} (hz : z ∈ band (P-1)) : z ∈ band P :=
  ⟨hz.1,by linarith [hz.2]⟩

theorem right {z : ℂ} (hz : z ∈ band (P-1)) : z+1 ∈ band P := by
  change 1 ≤ z.re ∧ z.re ≤ P-1 at hz
  change 1 ≤ (z+1).re ∧ (z+1).re ≤ P
  rw [add_re,one_re]
  constructor <;> linarith [hz.1,hz.2]

theorem low_left (P : ℝ) : Tendsto id (bottom (P-1)) (bottom P) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (low_im _),
    tendsto_principal.mpr ((low_mem _).mono fun _ hz => left hz)⟩

theorem low_right (P : ℝ) : Tendsto (fun z => z+1) (bottom (P-1)) (bottom P) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_,
    tendsto_principal.mpr ((low_mem _).mono fun _ hz => right hz)⟩
  simpa [Function.comp_def] using (low_im (P-1))

theorem lifted_step (g : Rotated s b (projection s E) φ)
    (u : NormalizedTransit.Normalized (restriction φ) v P Y)
    (hv : turn (-b) = turn v) (L : Lift s (band P) Y Z) (hz : z ∈ band (P-1)) :
    transition s b φ (Z z) (Z (z+1)) := by
  have hh : turn v * Y z ∈ ball (0:ℂ) (1/2) :=
    mem_ball_zero_iff.mpr ((u.small z (left hz)).trans_lt (by norm_num))
  obtain ⟨y,hy,he⟩ := g.normal.based.contains hh
  rw [transition,L.projects z (left hz),L.projects _ (right hz),PanelDisplacement.active,mem_ofPred_eq,hv]
  exact ⟨⟨⟨y,domain_sub hy,he⟩,(u.avoids (left hz)).1⟩,
    (u.abel _ (left hz) _ (right hz)).mpr rfl⟩

theorem constant_time (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (u : NormalizedTransit.Normalized (restriction φ) v P Y)
    (hi : Input (restriction φ) v) (hv : turn (-b) = turn v)
    (he : Tendsto (delay s b l E φ) (𝓝 (fixedPt (restriction φ) v)) (𝓝 t))
    (L : Lift s (band P) Y Z) (hz : z ∈ band (P-1)) :
    elapsed s b l E φ (Z z) (Z (z+1)) = t := by
  obtain ⟨c,hc⟩ := low_lift L u hi
  have hd := ((he.comp ((low_limit u).comp (low_left P))).add
    (hc.comp (low_right P))).sub (hc.comp (low_left P))
  rw [add_sub_cancel_right] at hd
  have hz' : ContinuousOn Z (band (P-1)) := L.cont.mono (fun _ hx => left hx)
  have ht' : ContinuousOn (fun x => Z (x+1)) (band (P-1)) :=
    L.cont.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => right hx)
  have hh (x : ℂ) (hx : x ∈ band (P-1)) :
      elapsed s b l E φ (Z x) (Z (x+1)) = elapsed s b l E φ (Z z) (Z (z+1)) :=
    coherent q g (convex_band _).isPreconnected hz' ht'
      (fun _ h => lifted_step g u hv L h) hx hz
  have hb : ∀ᶠ x in bottom (P-1), delay s b l E φ (Y x) + Z (x+1) - Z x =
      elapsed s b l E φ (Z z) (Z (z+1)) := by
    filter_upwards [low_mem _] with x hx
    rw [← hh x hx,elapsed,L.projects x (left hx)]
  have hn : NeBot (bottom (P-1)) := by
    rw [Filter.neBot_iff]
    intro h
    obtain ⟨c,hc⟩ := low_cut (show ∀ᶠ _ in bottom (P-1), False by rw [h];simp)
    exact hc (z.re+c*I) (by simpa [band,AttractingSector.target] using hz) (by simp)
  exact tendsto_nhds_unique tendsto_const_nhds (hd.congr' hb)

end LeanLibrary.ChildLift
