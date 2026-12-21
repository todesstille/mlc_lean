module

public import LeanLibrary.ComplexDynamics.LowerHornClock.Travel

/-! LowerHornClock — Bottom. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornClock
open LeanLibrary.TransportWinding
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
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

variable {E₀ : ℂ → ℂ}

/-- Cut below a fixed height on the left fundamental strip. -/
def lower (H : ℝ) : Set ℂ := band 2 ∩ {z | z.im ≤ -H}

theorem connected_lower (H : ℝ) : IsPreconnected (lower H) :=
  ((convex_band 2).inter (convex_halfSpace_im_le (-H))).isPreconnected

theorem eventually_lower (H : ℝ) : ∀ᶠ z in ChildLift.bottom 2, z ∈ lower H :=
  (low_mem 2).and ((low_im 2).eventually (eventually_le_atBot (-H)))

theorem nonempty_bottom : NeBot (ChildLift.bottom 2) := by
  rw [Filter.neBot_iff]
  intro h
  obtain ⟨c,hc⟩ := low_cut (show ∀ᶠ _ in ChildLift.bottom 2, False by rw [h];simp)
  exact hc (1+c*I) (by norm_num [band,AttractingSector.target]) (by simp)

theorem low_include (hB : 2 ≤ B) :
    Tendsto id (ChildLift.bottom 2) (ChildLift.bottom B) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (low_im _),
    tendsto_principal.mpr ((low_mem _).mono fun _ hz => ⟨hz.1,hz.2.trans hB⟩)⟩

theorem low_map (hm : MapsTo E₀ (lower H) (band B))
    (ht : ∀ w ∈ lower H, (E₀ w).im ≤ w.im + K) :
    Tendsto E₀ (ChildLift.bottom 2) (ChildLift.bottom B) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atBot.mpr ?_),
    tendsto_principal.mpr ((eventually_lower H).mono fun _ hw => hm hw)⟩
  intro b
  filter_upwards [eventually_lower H,(low_im 2).eventually (eventually_le_atBot (b-K))] with w hw hc
  exact (ht w hw).trans (by linarith)

def errorTerm (h : ℂ → ℂ) (a s : ℂ) (n : ℕ) (Y Z E₀ : ℂ → ℂ) (w : ℂ) :=
  ChildLift.factor s * Z (E₀ w) + travelLog h a n (Y (E₀ w)) - ChildLift.factor s * Z w

theorem bottom_zero (hi : Input h a) (u : NormalizedTransit.Normalized h a B Y)
    (L : Lift s (band B) Y Z) (hB : 2 ≤ B)
    (ht : Tendsto E₀ (ChildLift.bottom 2) (ChildLift.bottom B)) (n : ℕ) :
    Tendsto (errorTerm h a s n Y Z E₀) (ChildLift.bottom 2) (𝓝 0) := by
  obtain ⟨c,hc⟩ := low_lift L u hi
  have he := ((regular_log hi (fixed_trip hi n)).continuousAt.tendsto).comp ((low_limit u).comp ht)
  rw [zero_log hi] at he
  have hg := (((hc.comp ht).const_mul (ChildLift.factor s)).add he).sub
    ((hc.comp (low_include hB)).const_mul (ChildLift.factor s))
  rw [add_zero,sub_self] at hg
  exact hg

theorem project_error (hi : Input h a) (u : NormalizedTransit.Normalized h a B Y)
    (L : Lift s (band B) Y Z) (hw : w ∈ band B) (hz : E₀ w ∈ band B)
    (p : Trip h a n (Y (E₀ w)) (Y w)) :
    Complex.exp (errorTerm h a s n Y Z E₀ w) = 1 := by
  rw [errorTerm,Complex.exp_sub,Complex.exp_add,scale L hz,scale L hw,
    div_mul_eq_mul_div,project_log hi p,div_self]
  exact div_ne_zero (u.avoids hw).1 (by norm_num [criticalValue])

end LeanLibrary.LowerHornClock
