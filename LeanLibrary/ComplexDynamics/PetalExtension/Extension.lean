module

public import LeanLibrary.ComplexDynamics.PetalExtension.Edge

/-! Extension across the critical-value line and exact Abel identities up to the critical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalExtension

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S : Set ℂ} {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- Closed interval of real parts, including the critical point at zero. -/
def closedStrip (W : ℝ) := {w : ℂ | 0 ≤ w.re ∧ w.re ≤ W}

def extend (a : ℂ) (G U : ℂ → ℂ) (w : ℂ) :=
  if 1 ≤ w.re then U w else G (U (w+1)) / turn a

theorem right_value (hw : 1 ≤ w.re) : extend a G U w = U w := ite_eq_left hw

theorem left_value (hw : w.re < 1) :
    extend a G U w = G (U (w+1)) / turn a := ite_eq_right (not_le.mpr hw)

theorem successor (hw : w ∈ closedStrip (B-1)) : w+1 ∈ band B := by
  rw [closedStrip,mem_ofPred_eq] at hw
  change 1 ≤ (w+1).re ∧ (w+1).re ≤ B
  rw [add_re,one_re];constructor <;> linarith

theorem to_band (hw : w ∈ closedStrip (B-1)) (hu : 1 ≤ w.re) : w ∈ band B :=
  ⟨hu,by linarith [hw.2]⟩

variable (h : Clear f a B U) (p : Principal f S G)

include h in
theorem left_window (hw : w ∈ closedStrip (B-1)) (hu : w.re < 1) (hn : w ≠ 0) :
    U (w+1) ∈ CriticalInverse.window :=
  h.slit _ (successor hw) (by rw [add_re,one_re];linarith) (fun he => hn (add_eq_right.mp he))

include h in
theorem mark : extend a G U 1 = criticalValue := by rw [right_value one_re.ge,h.mark]

include h in
theorem vertex : extend a G U 0 = G criticalValue / turn a := by
  rw [left_value (by simp : (0:ℂ).re < 1),zero_add,h.mark]

include h p in
theorem domain (hw : w ∈ closedStrip (B-1)) : turn a * extend a G U w ∈ S := by
  rcases le_or_gt 1 w.re with hu|hu
  · rw [right_value hu]
    exact p.based.contains (mem_ball_zero_iff.mpr (by linarith [h.small _ (to_band hw hu)]))
  rw [left_value hu,mul_div_cancel₀ _ (turn_ne _)]
  by_cases hn : w = 0
  · rw [hn,zero_add,h.mark];exact p.point
  exact p.maps (left_window h hw hu hn)

include h p in
theorem forward (hw : w ∈ closedStrip (B-1)) :
    twist f (turn a) (extend a G U w) = U (w+1) := by
  rcases le_or_gt 1 w.re with hu|hu
  · rw [right_value hu]
    exact (h.abel _ (to_band hw hu) _ (successor hw)).mpr rfl
  rw [twist,left_value hu,mul_div_cancel₀ _ (turn_ne _)]
  by_cases hn : w = 0
  · rw [hn,zero_add,h.mark,p.value]
  exact p.right _ (left_window h hw hu hn)

include h p in
theorem univalent : InjOn (extend a G U) (closedStrip (B-1)) := by
  intro z hz w hw he
  apply add_right_cancel (b := (1:ℂ))
  apply h.univalent (successor hz) (successor hw)
  rw [← forward h p hz,← forward h p hw,he]

include h p in
theorem abel (hz : z ∈ closedStrip (B-1)) (hw : w ∈ closedStrip (B-1)) :
    twist f (turn a) (extend a G U z) = extend a G U w ↔ z+1 = w := by
  rw [forward h p hz]
  constructor
  · intro he
    have hg := congrArg (twist f (turn a)) he
    rw [forward h p hw,h.abel _ (successor hz) _ (successor hw)] at hg
    exact add_right_cancel hg
  · intro he
    subst w
    exact (right_value (show 1 ≤ (z+1).re from (successor hz).1)).symm

include h p in
theorem avoids (hw : w ∈ closedStrip (B-1)) :
    extend a G U w ∈ punctures (fixedPt f a) := by
  obtain ⟨hz,hs⟩ := h.avoids (successor hw)
  constructor
  · intro he
    have hh := forward h p hw
    rw [he,(origin_fixed p.based.base _).1] at hh
    exact hz hh.symm
  · intro he
    have hh := forward h p hw
    rw [he,twist,← lower_identification h p,p.right _ h.second] at hh
    exact hs hh.symm

end LeanLibrary.PetalExtension
