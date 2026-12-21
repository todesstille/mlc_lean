module

public import LeanLibrary.ComplexDynamics.TransportWinding.Regular

/-! TransportWinding — Prefix. -/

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

def along (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  (twist h (turn a))^[n] (U w)

theorem transport_prefix (d : Transport h Z a t Y U N n B ε) (hl : PetalMotion.Label h Z)
    (hi : J ≤ n) :
    AnalyticOnNhd ℂ (along h a U J) (band B) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (band B) ∧ ∀ w ∈ band B,
      U w * Complex.exp (G w) = along h a U J w ∧ ‖G w‖ ≤ 3000*J := by
  induction J with
  | zero =>
    exact ⟨d.analytic,fun _ => 0, fun _ _ => analyticAt_const,fun w _ => by simp [along]⟩
  | succ J ih =>
    obtain ⟨ha,G,hg,he⟩ := ih (by omega)
    let X := along h a U J
    have hc (w : ℂ) (hw : w ∈ band B) : ‖X w-Z (w+J)‖ < allowance :=
      (d.tracks w hw J (by omega)).trans_le d.accuracy
    have hn (w : ℂ) : along h a U (J+1) w = twist h (turn a) (X w) :=
      iterate_succ_apply' _ _ _
    have ht (w : ℂ) (hw : w ∈ band B) : w+J ∈ target := nat_target hw.1 J
    -- Translate the input of the orbit map before applying the one-step lemma.
    have hs (w : ℂ) (hw : w ∈ band B) :
        AnalyticAt ℂ (fun z => X (z-J)) (w+J) := by
      exact (ha w hw).comp_of_eq (f := fun z : ℂ => z-J)
        (analyticAt_id.fun_sub analyticAt_const) (add_sub_cancel_right _ _)
    have hu (w : ℂ) (hw : w ∈ band B) : ‖X (w+J-J)-Z (w+J)‖ < allowance := by
      rw [add_sub_cancel_right];exact hc _ hw
    constructor
    · rw [show along h a U (J+1) = fun z => twist h (turn a) (X z) from funext hn]
      intro w hw
      have hh := advance (U := fun z => X (z-J)) d.base hl (ht w hw) d.angle (hu w hw) (hs w hw)
      simpa only [add_sub_cancel_right] using
        hh.fun_comp (f := fun z : ℂ => z+J) (analyticAt_id.fun_add analyticAt_const)
    refine ⟨fun z => G z + stepLog h Z (turn a) (z+J) (X z),?_,?_⟩
    · intro w hw
      have hh := step_regular (U := fun z => X (z-J)) d.base hl (ht w hw) d.angle (hu w hw) (hs w hw)
      refine (hg w hw).fun_add ?_
      simpa only [add_sub_cancel_right] using
        hh.fun_comp (f := fun z : ℂ => z+J) (analyticAt_id.fun_add analyticAt_const)
    intro w hw
    constructor
    · rw [Complex.exp_add,← mul_assoc,(he w hw).1,
          ratio_eq d.base hl (ht w hw) d.angle (hc w hw),hn,multiple d.base]
    apply (norm_add_le _ _).trans
    rw [Nat.cast_succ]
    linarith [(he w hw).2,step_bound d.base hl (ht w hw) d.angle (hc w hw)]

end LeanLibrary.TransportWinding
