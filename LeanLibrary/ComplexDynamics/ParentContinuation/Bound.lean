module

public import LeanLibrary.ComplexDynamics.ParentContinuation.Geometry
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! ParentContinuation — Bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentContinuation
open LeanLibrary.CriticalUnion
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
variable {Y₀ : ℕ → ℂ → ℂ}

theorem patch (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) :
    Patch (CriticalUnion.joint h a G U H) U H := by
  have he {z : ℂ} (hz : z ∈ sourceSide) :
      CriticalUnion.joint h a G U H z = U (z+1) := by
    rw [mid_value (source_mid hz),criticalLift,PetalExtension.right_value]
    rw [add_re,one_re];linarith [hz.1]
  refine ⟨CriticalUnion.analytic d c p,?_,fun _ => he,?_,?_⟩
  · intro x hx y hy hxy
    rw [mid_value (show narrow x from hx),mid_value (show narrow y from hy)] at hxy
    exact point_inj c p hx hy hxy
  · intro z hz
    rw [he hz]
    have hm : z+1 ∈ band B := by
      change 1 ≤ (z+1).re ∧ (z+1).re ≤ B
      rw [add_re,one_re]
      constructor <;> linarith [hz.1,hz.2,d.strip.width]
    have hn := c.small _ hm
    rw [norm_mul] at hn
    linarith [mul_le_mul_of_nonneg_right (window_bounds d.strip.input.window_mem).2.1
      (norm_nonneg (U (z+1)))]
  intro z hz
  rw [CriticalUnion.high_value d c p hz]
  exact (mem_ball_zero_iff.mp (d.small (high_cone hz))).le.trans
    (by norm_num [QuantitativeInverse.radius])

theorem Patch.disk (d : Patch f U H) (hz : z.re = 0) : CriticalTransit.Disk f z 1 := by
  have hm : ball z 1 ⊆ CriticalUnion.middle := by
    intro w hw
    have hc := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_re,hz,sub_zero] at hc
    exact hc
  exact ⟨one_pos,d.analytic.mono (hm.trans subset_union_left),d.injective.mono hm⟩

theorem Patch.slope (d : Patch f U H) (hz : z.re = 0) : ‖deriv f z‖ ≤ 16 := by
  have h₀ : z ∈ sourceSide := ⟨hz.ge,by linarith⟩
  have h₁ : z+(1/2:ℂ) ∈ sourceSide := by norm_num [sourceSide,hz]
  have hw : ‖z+(1/2:ℂ)-z‖ = 1/2 := by simp
  have hc := ((d.disk hz).bounds (z := z+1/2)
    (mem_ball_iff_norm.mpr (hw.trans_lt (by norm_num)))).1
  rw [hw] at hc
  linarith [norm_sub_le_of_le (d.edge _ h₁) (d.edge _ h₀)]

def major (z : ℂ) := 1 + 16/(1-|z.re|)^2

theorem Patch.bound (d : Patch f U H) (hz : z ∈ CriticalUnion.middle) :
    ‖f z‖ ≤ major z := by
  have ht : |z.re| < 1 := hz
  have hu := ((d.disk (axis_re z)).bounds (z := z)
    (mem_ball_iff_norm.mpr ((axis_width z).trans_lt ht))).2
  rw [axis_width,div_one] at hu
  have h₀ : axisAt z ∈ sourceSide := by simp [sourceSide,axis_re]
  refine (norm_le_norm_sub_add _ (f (axisAt z))).trans ?_
  rw [major,add_comm]
  apply add_le_add (d.edge _ h₀)
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mpr
    (hu.trans ((mul_le_of_le_one_left (norm_nonneg _) ht.le).trans (d.slope (axis_re z))))

end LeanLibrary.ParentContinuation
