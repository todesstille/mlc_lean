module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Result

/-! The unwrapped physical displacement on a punctured collar. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelDisplacement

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

def changes (l : ℕ) (E : Label → ℂ → ℂ) : Label → ℂ → ℂ :=
  fun i w => E i w - w + l

theorem compatible (p : Full h V a s U B l E) (hw : w ∈ cell s i)
    (hv : v ∈ cell s j) (hi : panel s i w ∈ collar)
    (hj : panel s j v ∈ collar) (he : panel s i w = panel s j v) :
    changes l E i w = changes l E j v := by
  have hh := (p.patch.equal p.normal p.sign hw hv hi hj).mpr he
  unfold changes
  rcases (AlignedReturn.cylinder_eq p.sign).mp hh with ⟨m,hm⟩|⟨m,hm⟩
  · have eq := time_shift p.normal hw.1 hv.1 (p.patch.range _ _ hw)
      (p.patch.range _ _ hv) (p.patch.returns _ _ hw) (p.patch.returns _ _ hv) hm
    linear_combination hm + eq
  · have eq := time_shift p.normal hv.1 hw.1 (p.patch.range _ _ hv)
      (p.patch.range _ _ hw) (p.patch.returns _ _ hv) (p.patch.returns _ _ hw) hm
    linear_combination -hm - eq

theorem represent (p : Full h V a s U B l E) (hw : w ∈ cell s i)
    (hz : z ∈ collar) (he : panel s i w = z) :
    descend s (changes l E) z = changes l E i w := by
  have hp : ∃ t : Label × ℂ, t.2 ∈ cell s t.1 ∧ panel s t.1 t.2 = z :=
    ⟨(i,w),hw,he⟩
  rw [descend,dite_eq_left hp]
  exact compatible p hp.choose_spec.1 hw (by rw [hp.choose_spec.2];exact hz)
    (by rw [he];exact hz) (hp.choose_spec.2.trans he.symm)

theorem continuous (p : Full h V a s U B l E) (hz : z ∈ punctured) :
    ContinuousAt (descend s (changes l E)) z := by
  obtain ⟨w,hw,he⟩ := ModelCollar.fundamental p.sign (ModelCollar.model_ne hz.1 hz.2)
  have old := p.atlas.pieces hz hw he
  have data : Pieces (descend s (changes l E)) z (piece s w z) (formula s w z (changes l E)) :=
    ⟨old.cover,old.closed,fun _ _ h' => represent p h'.2.1 h'.1.1 h'.2.2⟩
  apply data.continuous
  intro k hk
  have hc : ContinuousOn (changes l E k.1) (cell s k.1) :=
    ((p.patch.continuous _).sub continuousOn_id).add continuousOn_const
  exact (hc _ hk.2.1).comp (arg_analytic s w hz k).continuousAt.continuousWithinAt
    (fun _ hx => hx.2.1)

end LeanLibrary.PanelDisplacement
