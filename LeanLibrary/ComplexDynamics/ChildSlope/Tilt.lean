module

public import LeanLibrary.ComplexDynamics.ChildSlope.Bound

/-! ChildSlope — Tilt. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildSlope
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

theorem tilt (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (ht : |a⁻¹.im| ≤ ρ*a⁻¹.re) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (d : Transport h Z a t (LiftPassage.projected h a W N) U N n B ε)
    (hl : PetalMotion.Label h Z) (q : Lift s (band B) U Y)
    (h1 : (1:ℂ) ∈ band B) (hz : z ∈ band B) :
    |(Y z).re| ≤ intercept n ρ + 4*ρ*|(Y z).im| := by
  have ha := p.control.input
  have hc : ‖fixedPt h a‖ ≤ 1 := by linarith [ha.upper,ha.small]
  have hs : fixedPt h a ≠ 0 := norm_pos_iff.mp
    (by linarith [ha.lower,norm_pos_iff.mpr ha.nonzero])
  obtain ⟨hw,hb⟩ := cylinder_log p hp ht hn hc hs
  obtain ⟨G,hg,he⟩ := TransportWinding.compare d hl
  have hw' : ContinuousOn (fun z => coord h a W N (t+z)) (band B) :=
    hw.comp (continuous_const.add continuous_id).continuousOn d.inside
  refine bound (x := fixedPt h a) q h1 hp hg.continuousOn hw' ?_
    (fun z hz => (he z hz).2) ?_ hz
  · intro w h
    rw [(he w h).1]
    exact (hb _ (d.inside w h)).1
  · intro w h
    rw [(he w h).1]
    exact (hb _ (d.inside w h)).2

theorem precise_tilt (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hi : Sign i)
    (ht : |a⁻¹.im| ≤ d.ρ*a⁻¹.re)
    (q : Lift s (band (a⁻¹.re-C+1)) (T h V a i) Y) (hz : z ∈ band (a⁻¹.re-C+1)) :
    |(Y z).re| ≤ intercept (d.J+1) d.ρ + 4*d.ρ*|(Y z).im| := by
  obtain ⟨N,t,hN,b⟩ := e.data _ _ hb _ ha hn hr _ hi
  obtain ⟨h₁,_,_,h₂⟩ := e.setup.supply h V hb a ha hn hr
  have hp := e.setup.setup.start hb.base (ball_subset_ball e.setup.small ha)
    ⟨hn,hr.trans (le_abs_self _)⟩ h₁
  have hd := e.setup.setup.setup
  exact tilt hp ((mul_pos AbelSeam.cost_pos hd.step).le.trans hd.budget)
    ht (h₂ N hN).1 b.setup.transport (e.label _ hb.base) q
    ⟨show 1 ≤ (1:ℂ).re by simp,by rw [one_re]; exact b.setup.panel.clear.width⟩ hz

end LeanLibrary.ChildSlope
