module

public import LeanLibrary.ComplexDynamics.ReflectedChild.Orientation
public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Result

/-! ReflectedChild — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedChild
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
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
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

theorem flipped_time (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (u : NormalizedTransit.Normalized (mirror (restriction φ)) (angleMirror v) P Y)
    (hi : Input (restriction φ) v) (hv : turn (-b) = turn v)
    (he : Tendsto (delay s b l E φ) (𝓝 (fixedPt (restriction φ) v)) (𝓝 t))
    (L : Lift (-s) (band P) Y Z) (hz : z ∈ band (P-1)) :
    elapsed s b l E φ (conj (Z z)) (conj (Z (z+1))) = t := by
  obtain ⟨c,hc₀⟩ := low_lift L u (input hi)
  have hc : Tendsto (fun w => conj (Z w)) (bottom P) (𝓝 (conj c)) :=
    (continuous_conj.tendsto c).comp hc₀
  have hy : Tendsto (fun w => conj (Y w)) (bottom P) (𝓝 (fixedPt (restriction φ) v)) := by
    have hh := (continuous_conj.tendsto _).comp (low_limit u)
    rwa [mirror_fixed_point hi.base hi.window_mem,starRingEnd_self_apply] at hh
  have hd := ((he.comp (hy.comp (low_left P))).add
    (hc.comp (low_right P))).sub (hc.comp (low_left P))
  rw [add_sub_cancel_right] at hd
  have hz' : ContinuousOn Z (band (P-1)) := L.cont.mono (fun _ hx => left hx)
  have ht' : ContinuousOn (fun x => Z (x+1)) (band (P-1)) :=
    L.cont.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => right hx)
  have hh (x : ℂ) (hx : x ∈ band (P-1)) :
      elapsed s b l E φ (conj (Z x)) (conj (Z (x+1))) = elapsed s b l E φ (conj (Z z)) (conj (Z (z+1))) :=
    coherent q g (convex_band _).isPreconnected (continuous_conj.comp_continuousOn hz')
      (continuous_conj.comp_continuousOn ht') (fun _ h => child_step g u hv L h) hx hz
  have hb : ∀ᶠ x in bottom (P-1), delay s b l E φ (conj (Y x)) + conj (Z (x+1)) - conj (Z x) =
      elapsed s b l E φ (conj (Z z)) (conj (Z (z+1))) := by
    filter_upwards [low_mem _] with x hx
    rw [← hh x hx,elapsed,flip q.sign,L.projects x (left hx)]
  have hn : NeBot (bottom (P-1)) := by
    rw [Filter.neBot_iff]
    intro h
    obtain ⟨c,hc⟩ := low_cut (show ∀ᶠ _ in bottom (P-1), False by rw [h];simp)
    exact hc (z.re+c*I) (by simpa [band,AttractingSector.target] using hz) (by simp)
  exact tendsto_nhds_unique tendsto_const_nhds (hd.congr' hb)

theorem flipped_clock (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hc : Input (restriction φ) v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ))
    (u : NormalizedTransit.Normalized (mirror (restriction φ)) (angleMirror v) P Y) :
    ∃ Z, Lift s (band P) (mirror Y) Z ∧
      ∀ z ∈ band (P-1), transition s (angle h a s) φ (Z z) (Z (z+1)) ∧
        elapsed s (angle h a s) l E φ (Z z) (Z (z+1)) = k.natAbs := by
  obtain ⟨Z,hZ⟩ := normalized_lift (flip_sign q.sign) u
  obtain ⟨hv,he⟩ := PanelCalibration.digit q g f hm ht hs hc hd hu
  refine ⟨mirror Z,reflected_lift hZ q.sign,fun z hz => ?_⟩
  simp only [mirror,map_add,map_one]
  exact ⟨child_step g u hv hZ (conj_band hz),flipped_time q g u hc hv he hZ (conj_band hz)⟩

end LeanLibrary.ReflectedChild
