module

public import LeanLibrary.ComplexDynamics.BandContinuation.Extend

/-! BandContinuation — Propagate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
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
theorem propagate {T : ℂ → ℂ}
    (d : ConicalChart.Room h a U B H)
    (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E) (g : Rotated s b (projection s E) φ)
    (hm : 0 < m) (ha : IsPreconnected A)
    (hz : AnalyticOnNhd ℂ Z A) (ht : AnalyticOnNhd ℂ T A)
    (hleft : ∀ w ∈ A, Z w ∈ cover H) (hright : ∀ w ∈ A, T w ∈ cover H)
    (hstep : ∀ w ∈ A, transition s b φ (Z w) (T w) ∧ elapsed s b l E φ (Z w) (T w) = m)
    (hx : x ∈ A) (hl : narrow (Z x)) (hr : narrow (T x)) (hx' : 0 < (T x).re) {w : ℂ} (hw : w ∈ A) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) m
      (joint h a G U H (Z w)) (joint h a G U H (T w)) := by
  let f := twist h (turn a)
  let F := joint h a G U H
  have hd (z : ℂ) (h : z ∈ A) (hp : 0 < (T z).re)
      (hx : narrow (Z z)) (hy : narrow (T z)) :
      Travel f (PetalExtension.source S₀ a) m (F (Z z)) (F (T z)) := by
    unfold F
    rw [mid_value hx,mid_value hy]
    exact direct c p q g (hstep _ h).1 (hstep _ h).2 hm hx hy hp
  by_cases he : w = x
  · subst w
    exact hd x hx hx' hl hr
  have path (z : ℂ) (h : z ∈ A) :=
    full_time d c p q g (hstep _ h).1 (hstep _ h).2 (hleft _ h) (hright _ h)
  have hc : AnalyticOnNhd ℂ (fun z => f^[m] (F (Z z))) A := by
    intro z h
    have hs : PetalProjection.Segment f (PetalExtension.source S₀ a) (F (Z z)) m :=
      fun j hj => ((path _ h).path j (by omega)).1
    exact (TransitionGerm.segment_analytic (PetalExtension.twist_analytic p.based) hs).comp
      (f := F ∘ Z) ((CriticalUnion.analytic d c p _ (hleft _ h)).comp (hz _ h))
  have hr' : AnalyticOnNhd ℂ (F ∘ T) A :=
    fun z h => (CriticalUnion.analytic d c p _ (hright _ h)).comp (ht z h)
  refine ⟨?_,fun j hj => (path _ hw).path j (by omega)⟩
  apply hc.eqOn_of_preconnected_of_mem_closure hr' ha hx _ hw
  have hacc := accPt_iff_frequently.mp (ha.preperfect_of_nontrivial ⟨w,hw,x,hx,he⟩ x hx)
  have hh : ∀ᶠ z in 𝓝 x, 0 < (T z).re :=
    (continuous_re.continuousAt.comp (ht x hx).continuousAt).eventually (lt_mem_nhds hx')
  rw [mem_closure_iff_frequently]
  have hs : ∀ᶠ z in 𝓝 x, Z z ∈ CriticalUnion.middle ∧ T z ∈ CriticalUnion.middle :=
    ((hz _ hx).continuousAt.eventually (CriticalUnion.middle_open.mem_nhds hl)).and
      ((ht _ hx).continuousAt.eventually (CriticalUnion.middle_open.mem_nhds hr))
  exact (hacc.and_eventually (hh.and hs)).mono fun z h =>
    ⟨(hd z h.1.2 h.2.1 h.2.2.1 h.2.2.2).endpoint,h.1.1⟩

end LeanLibrary.BandContinuation
