module

public import LeanLibrary.ComplexDynamics.MovingHornLog.Incoming

/-! MovingHornLog — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingHornLog
open LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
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

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}
variable {A₀ : ℕ → Set ℂ} {c : ℂ}

theorem outgoing_data (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C) (hg : Chart g C)
    (hs : Sign s) (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i)) :
    Data (OutletSelectionLimit.shifted a₀ G₀) (OutletSelectionLimit.shifted a₀ X)
      g s (outlet C) := by
  refine ⟨hs,convex_halfSpace_re_lt C,b.regular,fun _ hz => (d.omits b hg hz).1,
    fun _ hz => d.motion b hz,?_⟩
  intro K hk hi
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  let T (i : ℕ) := fun z => z+(a₀ i)⁻¹
  filter_upwards [hL,d.frames,d.range.room,
    d.range.grows.eventually (eventually_ge_atTop (1+r))] with i hl hf hB ht
  have hm : MapsTo (T i) K (band (M i)) := by
    intro z hz
    have hc : ‖z‖ ≤ r := hr z hz
    have hu : z.re < C := hi hz
    change 1 ≤ (z+(a₀ i)⁻¹).re ∧ (z+(a₀ i)⁻¹).re ≤ M i
    rw [add_re]
    constructor <;> linarith [(abs_le.mp ((abs_re_le_norm _).trans hc)).1]
  refine ⟨hl.cont.comp (continuous_id.add continuous_const).continuousOn hm,?_,
    fun z hz => ChildLift.scale (z := T i z) hl (hm hz)⟩
  have ha := (lift_analytic hl hf.data.2.analytic).comp
    (show AnalyticOn ℂ (T i) K from
      (show AnalyticOnNhd ℂ (T i) K from fun _ _ =>
        analyticAt_id.add analyticAt_const).analyticOn) hm
  exact fun _ hz => ha.analyticAt (mem_interior_iff_mem_nhds.mp hz)

theorem outgoing (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C) (hg : Chart g C)
    (hs : Sign s) (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i))
    {p : ℕ → ℂ} (hx : x ∈ outlet C)
    (hp : Tendsto p atTop (𝓝 x)) (ht : Tendsto (fun i => X i (p i + (a₀ i)⁻¹)) atTop (𝓝 c)) :
    ∃ Z, Reading (OutletSelectionLimit.shifted a₀ X) g Z s (outlet C) ∧ Z x = c :=
  (outgoing_data d b hg hs hL).moving
    ⟨hx,hp.eventually ((outlet_open C).eventually_mem hx),hp,ht⟩
    (mem_interior_iff_mem_nhds.mpr ((outlet_open C).mem_nhds hx))

end LeanLibrary.MovingHornLog
