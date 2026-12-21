module

public import LeanLibrary.ComplexDynamics.LocatedReturn.Ready

/-! Increase the common return time without changing the map on the cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocatedReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

def previous (E : Label → ℂ → ℂ) (i : Label) (w : ℂ) := E i w - 1

theorem back (h₀ : CriticalInverse.Based h S)
    (hf : Full h (PetalExtension.source S a) a s U B l E)
    (he : NearEnd a (11000*l) (cell s) E)
    (ht : 11000*(l:ℝ)+4 ≤ a⁻¹.re) :
    Full h (PetalExtension.source S a) a s U B (l+1) (previous E) ∧
    projection s (previous E) = projection s E ∧
    NearEnd a (11000*((l+1:ℕ):ℝ)) (cell s) (previous E) := by
  have hp := hf.patch
  have hm {i : Label} {w : ℂ} (hw : w ∈ cell s i) : previous E i w ∈ innerBand B := by
    simp only [previous,innerBand,mem_ofPred_eq,sub_re,one_re]
    constructor <;> linarith [he i _ hw,(hp.range _ _ hw).2]
  have hx {i : Label} {w : ℂ} (hw : w ∈ cell s i) :
      twist h (turn a) (U (previous E i w)) = U (E i w) :=
    (hf.normal.abel _ (PerturbedAtlas.inside (hm hw)) _
      (PerturbedAtlas.inside (hp.range _ _ hw))).mpr (sub_add_cancel _ _)
  refine ⟨⟨hf.sign,hf.normal,⟨fun _ _ hw => hm hw,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro i w hw
    rw [iterate_succ_apply,hx hw,hp.returns _ _ hw]
  · exact fun i => (hp.continuous i).sub continuousOn_const
  · exact fun i w hw h₁ h₂ => (hp.analytic i w hw h₁ h₂).sub analyticWithinAt_const
  · intro i j w hw hv
    rw [previous,previous,sub_left_inj,hp.same i j w hw hv]
  · intro i j w hw hv
    rw [previous,previous,sub_add_cancel,eq_sub_iff_add_eq,hp.across i j w hw hv]
  · intro i w hw
    have hu := PerturbedAtlas.inside (hm hw)
    refine ⟨by rw [iterate_succ_apply,hx hw,(hf.paths i w hw).endpoint],?_⟩
    rintro (_|k) hk
    · exact ⟨h₀.contains (mem_ball_zero_iff.mpr (by linarith [hf.normal.small _ hu] :
        ‖turn a * U (previous E i w)‖ < 1/2)),(hf.normal.avoids hu).1⟩
    rw [iterate_succ_apply,hx hw]
    exact (hf.paths i w hw).path k (by omega)
  · funext i w
    exact congrArg (criticalValue * ·) ((cylinder_eq hf.sign).mpr (Or.inl ⟨1,by simp [previous]⟩))
  · intro i w hw
    rw [previous,sub_re,one_re,Nat.cast_succ]
    linarith [he i _ hw]

theorem Good.extend (h₀ : CriticalInverse.Based h S)
    (hf : Good h (PetalExtension.source S a) a s U B l)
    (hn : l ≤ m) (ht : 11000*(m:ℝ)+4 ≤ a⁻¹.re) :
    Good h (PetalExtension.source S a) a s U B m := by
  induction m,hn using Nat.le_induction with
  | base => exact hf
  | succ k hk ih =>
    rw [Nat.cast_succ] at ht
    obtain ⟨E,φ,hf,hr,he⟩ := ih (by linarith)
    obtain ⟨hf',hh,he'⟩ := back h₀ hf he (by linarith)
    exact ⟨_,φ,hf',by rw [hh];exact hr,he'⟩

end LeanLibrary.LocatedReturn
