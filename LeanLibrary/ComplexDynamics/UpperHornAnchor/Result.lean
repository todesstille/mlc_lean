module

public import LeanLibrary.ComplexDynamics.UpperHornAnchor.Decay

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Schwarz

/-! UpperHornAnchor — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UpperHornAnchor
open LeanLibrary.LowerHornClock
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

def defect (a : ℂ) (l : ℕ) (E₀ : ℂ → ℂ) (z : ℂ) := E₀ z - z + l - a⁻¹

theorem roof_high (hz : z ∈ roof H) : H ≤ |z.im| :=
  (show H < z.im from hz.2).le.trans (le_abs_self _)

theorem data (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (b : Band t r N n)
    (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (ha : 0 < a.re)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) :
    SeamData (defect a l (PhysicalFlight.entry h a D W N l t))
      (PhysicalFlight.threshold D n K) (330*r) := by
  let H₀ := PhysicalFlight.threshold D n K
  have he {w : ℂ} (hw : w ∈ roof H₀) :=
    (PhysicalFlight.sufficient b hw.1 hD hk (roof_high hw)).2
  have eq {w : ℂ} (hw : w ∈ roof H₀) :
      defect a l (PhysicalFlight.entry h a D W N l t) w =
        BridgeMotion.start h a D W N n (w+t) - (w+t) + n - a⁻¹ := by
    rw [defect,(entry_pad p hn win (he hw) hm ht).1,PhysicalFlight.entry,Nat.cast_sub hm]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    have hu := (entry_regular p hn (entry_pad p hn win (he hw) hm ht).2).1
    exact ((hu.sub analyticAt_id).add analyticAt_const).sub analyticAt_const
  · intro w hw
    have hu := (high_start p hn win (he hw)).2.2.2
    rw [eq hw,show BridgeMotion.start h a D W N n (w+t) - (w+t) + n - a⁻¹ =
      BridgeMotion.start h a D W N n (w+t) - (w+t+a⁻¹) + n by ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_natCast]
    linarith [win.upper]
  · intro w hw hh
    have hu : w ∈ roof H₀ := ⟨⟨hw.ge,by linarith⟩,hh⟩
    have hu' : w+1 ∈ roof H₀ := ⟨by simp [CubicLog.strip,hw];norm_num,by simpa⟩
    rw [eq hu,eq hu',add_right_comm w 1 t,
      high_add p hn win (he hu) (by rw [add_right_comm w t 1];exact (he hu').1)]
    ring
  have hh := signed_limit (s := 1) (Or.inl rfl) ha p hn win b
  have heq : (1:ℂ)*angle h a 1 = a⁻¹ := by simp [angle]
  rw [heq] at hh
  have hlim := hh.sub_const a⁻¹
  rw [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop H₀)]
    with j hj
  exact (eq (w := level 1 j 1) ⟨level_strip (Or.inl rfl) _ (by norm_num),
    by simpa [level] using hj⟩).symm

/-- Uniform in the padding length and the perturbation, including the closed sides. -/
theorem estimate (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (b : Band t r N n)
    (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (ha : 0 < a.re)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hw : w ∈ CubicLog.strip) (hh : PhysicalFlight.threshold D n K < w.im) :
    ‖PhysicalFlight.entry h a D W N l t w - w + l - a⁻¹‖ ≤
      330*r * Real.exp (-2*Real.pi*(w.im-PhysicalFlight.threshold D n K)) :=
  (data p hn win b hD hk ha hm ht).decay ⟨hw,hh⟩

end LeanLibrary.UpperHornAnchor
