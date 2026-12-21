module

public import LeanLibrary.ComplexDynamics.TransportWinding.Log

/-! TransportWinding — Regular. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransportWinding
open LeanLibrary.PassageLog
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

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

theorem step_regular (hh : h ∈ baseClass) (hl : PetalMotion.Label h Z)
    (hw : w ∈ target) (hb : ‖b-1‖ < allowance) (hx : ‖U w-Z w‖ < allowance)
    (hu : AnalyticAt ℂ U w) :
    AnalyticAt ℂ (fun z => stepLog h Z b z (U z)) w := by
  have he := (hl.safe w hw).near (NormalizedTransit.rotated (hl.safe w hw) hb hx)
  have hc := (slope_analytic (base_data hh)).1
  have h₀ : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hw' : w+1 ∈ target := by simpa using nat_target hw 1
  have ht := reference_lower hh hl.toReference hw
  have hs : slopeMap h (Z w) ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₁ : AnalyticAt ℂ (fun z => b*U z) w := analyticAt_const.fun_mul hu
  have h₂ : AnalyticAt ℂ (fun z => multiplierAt h b (U z)) w :=
    analyticAt_const.fun_mul ((hc _ (mem_ball_zero_iff.mpr (by linarith : ‖b*U w‖ < 1/2))).comp_of_eq h₁ rfl)
  have h₃ : AnalyticAt ℂ (fun z => slopeMap h (Z z)) w :=
    (hc _ (mem_ball_zero_iff.mpr (by linarith [(hl.small w hw).2] : ‖Z w‖ < 1/2))).comp
      (hl.analytic _ hw)
  have h₄ : AnalyticAt ℂ (fun z => Z (z+1)) w :=
    (hl.analytic _ hw').fun_comp (f := fun z => z+1) (analyticAt_id.fun_add analyticAt_const)
  exact ((h₂.div h₃ hs).clog (ratio_slit hh hl.toReference hw hb hx)).fun_add
    (((h₄.div analyticAt_const h₀).clog (reference_slit hl hw')).fun_sub
      (((hl.analytic _ hw).div analyticAt_const h₀).clog (reference_slit hl hw)))

theorem advance (hh : h ∈ baseClass) (hl : PetalMotion.Label h Z)
    (hw : w ∈ target) (hb : ‖b-1‖ < allowance) (hx : ‖U w-Z w‖ < allowance)
    (hu : AnalyticAt ℂ U w) : AnalyticAt ℂ (fun z => twist h b (U z)) w := by
  have he := (hl.safe w hw).near (NormalizedTransit.rotated (hl.safe w hw) hb hx)
  have ha : AnalyticAt ℂ (fun z => b*U z) w := analyticAt_const.fun_mul hu
  exact ((base_data hh).analytic _ (mem_ball_zero_iff.mpr
    (by linarith : ‖b*U w‖ < 1/2))).comp_of_eq ha rfl

end LeanLibrary.TransportWinding
