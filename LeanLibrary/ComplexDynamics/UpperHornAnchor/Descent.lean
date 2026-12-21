module

public import LeanLibrary.ComplexDynamics.UpperHornAnchor.Seam

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Schwarz

/-! UpperHornAnchor — Descent. -/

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

theorem SeamData.germ (d : SeamData f H K) (h₁ : 1 ≤ z.re)
    (h₂ : z.re < 2) (hh : H < z.im) : AnalyticAt ℂ (f ∘ wrap) z := by
  have ha := d.regular _ (show z ∈ roof H from ⟨⟨h₁,h₂.le⟩,hh⟩)
  have he : ∀ᶠ u in 𝓝 z, u.re < 2 ∧ H < u.im :=
    (continuous_re.continuousAt.eventually (gt_mem_nhds h₂)).and
      (continuous_im.continuousAt.eventually (lt_mem_nhds hh))
  apply ha.congr
  rcases h₁.eq_or_lt with heq | hlt
  · have hh' : 0 < z.re := by linarith
    filter_upwards [he,d.join heq.symm hh,
      continuous_re.continuousAt.eventually (lt_mem_nhds hh')] with u hu hx hp
    by_cases h : 1 ≤ u.re
    · simp [wrap_same h hu.1]
    have hy : ⌊u.re⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
    simp [wrap,hy,hx]
  filter_upwards [he,continuous_re.continuousAt.eventually (lt_mem_nhds hlt)] with u hu hx
  simp [wrap_same (le_of_lt hx) hu.1]

theorem SeamData.above (d : SeamData f H K) (hh : H < z.im) :
    DifferentiableAt ℂ (f ∘ wrap) z ∧ ‖(f ∘ wrap) z‖ ≤ K := by
  obtain ⟨hl,hu⟩ := wrap_real z
  have h : H < (wrap z).im := by rwa [wrap_im]
  refine ⟨?_,d.bounded _ ⟨⟨hl,hu.le⟩,h⟩⟩
  let k := ⌊z.re⌋
  have ha := (d.germ hl hu h).differentiableAt.comp (f := fun u : ℂ => u-k+1) z
    (show DifferentiableAt ℂ (fun u : ℂ => u-k+1) z from
    (differentiableAt_id.sub_const _).add_const _)
  apply ha.congr_of_eventuallyEq
  filter_upwards with u
  change (f ∘ wrap) u = (f ∘ wrap) (u-k+1)
  have hp := periodic_wrap f
  rw [Complex.ofReal_one] at hp
  rw [hp]
  simpa using ((hp.zsmul k).sub_eq u).symm

theorem SeamData.at_zero (d : SeamData f H K) :
    DifferentiableAt ℂ (Periodic.cuspFunction 1 (f ∘ wrap)) 0 ∧
    Periodic.cuspFunction 1 (f ∘ wrap) 0 = 0 := by
  have hh : ∀ᶠ z in comap Complex.im atTop, H < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop H)
  have hb : BoundedAtFilter (comap Complex.im atTop) (f ∘ wrap) := by
    exact Asymptotics.IsBigO.of_bound K (hh.mono fun _ hz => by simpa using (d.above hz).2)
  have hd := Periodic.differentiableAt_cuspFunction_zero zero_lt_one (periodic_wrap f)
    (hh.mono fun _ hz => (d.above hz).1) hb
  refine ⟨hd,?_⟩
  have he : Tendsto (fun j : ℕ => level 1 j 1) atTop (comap Complex.im atTop) := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def,level] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj := hd.continuousAt.tendsto.comp
    (((Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds).comp he)
  apply tendsto_nhds_unique hj
  apply d.anchor.congr'
  filter_upwards [he.eventually hh] with j h
  rw [Function.comp_apply,Function.comp_apply,
    Periodic.eq_cuspFunction one_ne_zero (periodic_wrap f),d.read ⟨by norm_num [level,CubicLog.strip],h⟩]

end LeanLibrary.UpperHornAnchor
