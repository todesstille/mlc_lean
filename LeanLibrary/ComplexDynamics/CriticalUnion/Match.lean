module

public import LeanLibrary.ComplexDynamics.CriticalUnion.Row

/-! CriticalUnion — Match. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}

theorem match_row (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ high H) (hm : narrow z) :
    criticalLift a G U z = ConicalChart.sheet h a U H (z+1) := by
  change H+32*(|z.re|+7) < |z.im| at hz
  have ha : AnalyticOnNhd ℂ (criticalLift a G U) (row z.im) :=
    fun _ hu => point_analytic c p hu.1
  have hb : AnalyticOnNhd ℂ (fun u => ConicalChart.sheet h a U H (u+1)) (row z.im) := by
    intro w hw
    have hc : w+1 ∈ cone H := by
      change H+32*(|(w+1).re|+4) < |(w+1).im|
      rw [add_re,one_re,add_im,one_im,add_zero,hw.2]
      linarith [hw.1,abs_add_le w.re 1,abs_one (α := ℝ),abs_nonneg z.re]
    exact (d.regular _ hc).fun_comp (f := fun u => u+1) (analyticAt_id.fun_add analyticAt_const)
  let u := (1/2:ℂ)+z.im*I
  have hu : u ∈ row z.im := by norm_num [row,u]
  have hc : u+1 ∈ LocalShift.entry H := by
    norm_num [LocalShift.entry,u]
    linarith [abs_nonneg z.re]
  have hh : ContinuousAt (fun v : ℂ => v+1) u := by fun_prop
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_row _).isPreconnected hu ?_
    (show z ∈ row z.im from ⟨hm,rfl⟩)
  filter_upwards [hh ((entry_open H).mem_nhds hc)] with x hx
  change x+1 ∈ LocalShift.entry H at hx
  rw [criticalLift,PetalExtension.right_value hx.1.le,d.agrees hx]

theorem mid_value (hz : narrow z) : joint h a G U H z = criticalLift a G U z :=
  ite_eq_left hz

theorem high_value (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ high H) :
    joint h a G U H z = ConicalChart.sheet h a U H (z+1) := by
  unfold joint
  split_ifs with hh
  · exact match_row d c p hz hh
  rfl

theorem analytic (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) :
    AnalyticOnNhd ℂ (joint h a G U H) (cover H) := by
  intro z hz
  rcases hz with hm|hh
  · apply (point_analytic c p (z := z) hm).congr
    filter_upwards [middle_open.mem_nhds hm] with x hx using (mid_value hx).symm
  apply ((d.regular _ (high_cone hh)).fun_comp (f := fun u => u+1)
    (analyticAt_id.fun_add analyticAt_const)).congr
  filter_upwards [(high_open H).mem_nhds hh] with x hx using (high_value d c p hx).symm

end LeanLibrary.CriticalUnion
