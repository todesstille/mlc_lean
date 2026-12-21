module

public import LeanLibrary.ComplexDynamics.LowerHornClock.Result

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Schwarz

/-! Uniform decay of the centered upper entry. -/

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

def roof (H : ℝ) : Set ℂ := CubicLog.strip ∩ {z | H < z.im}

structure SeamData (f : ℂ → ℂ) (H K : ℝ) : Prop where
  regular : AnalyticOnNhd ℂ f (roof H)
  bounded : ∀ z ∈ roof H, ‖f z‖ ≤ K
  seam : ∀ z : ℂ, z.re = 1 → H < z.im → f (z+1) = f z
  anchor : Tendsto (fun j : ℕ => f (level 1 j 1)) atTop (𝓝 0)

def wrap (z : ℂ) : ℂ := z - (⌊z.re⌋ : ℂ) + 1

theorem wrap_real (z : ℂ) : 1 ≤ (wrap z).re ∧ (wrap z).re < 2 := by
  simp only [wrap,add_re,sub_re,intCast_re,one_re]
  constructor <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]

theorem wrap_im (z : ℂ) : (wrap z).im = z.im := by simp [wrap]

theorem periodic_wrap (f : ℂ → ℂ) : Function.Periodic (f ∘ wrap) ((1:ℝ):ℂ) := by
  intro z
  simp only [Function.comp_apply,wrap,ofReal_one,add_re,one_re,Int.floor_add_one,
    Int.cast_add,Int.cast_one]
  rw [add_sub_add_right_eq_sub]

theorem wrap_same (hz : 1 ≤ z.re) (hu : z.re < 2) : wrap z = z := by
  have he : ⌊z.re⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
  simp [wrap,he]

theorem SeamData.read (d : SeamData f H K) (hz : z ∈ roof H) : (f ∘ wrap) z = f z := by
  by_cases hu : z.re < 2
  · rw [comp_apply,wrap_same hz.1.1 hu]
  have he : z.re = 2 := le_antisymm hz.1.2 (by linarith)
  have he' : ⌊z.re⌋ = 2 := by rw [he];norm_num
  have hw : wrap z = z-1 := by rw [wrap,he'];push_cast;ring
  rw [comp_apply,hw,← d.seam (z-1) (by simp;linarith) (by simpa using hz.2),
    sub_add_cancel]

theorem SeamData.join (d : SeamData f H K) (hz : z.re = 1) (hh : H < z.im) :
    ∀ᶠ u in 𝓝 z, f (u+1) = f u := by
  have hl := d.regular z ⟨⟨by linarith,by linarith⟩,hh⟩
  have hr := d.regular (z+1) ⟨by simp [CubicLog.strip,hz];norm_num,by simpa⟩
  have hg : AnalyticAt ℂ (fun u => f (u+1)) z :=
    hr.comp (f := fun u => u+1) (analyticAt_id.add analyticAt_const)
  apply (hg.frequently_eq_iff_eventually_eq hl).mp
  apply frequently_iff_forall_eventually_exists_and.mpr
  intro q hq
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp hq
  let v : ℂ := z+(r/2:ℝ)*I
  have hi : v.im = z.im+r/2 := by simp [v]
  refine ⟨v,d.seam _ (by simp [v,hz]) (by linarith),hb ?_⟩
  constructor
  · rw [mem_ball,dist_eq_norm]
    simp [v,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    linarith
  intro he
  change v = z at he
  rw [he] at hi
  linarith

end LeanLibrary.UpperHornAnchor
