module

public import LeanLibrary.ComplexDynamics.CuspMirror.Branches

/-! CuspMirror — Simple. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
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


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem real_iterate (n : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ (quadraticMap (param 0))^[n] 0 = (b:ℂ) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,_,h⟩ := ih
    refine ⟨b^2+1/4,by positivity,?_⟩
    rw [iterate_succ_apply',h,quadraticMap,param,cardioidParam,turn_jet.2.1]
    push_cast;ring

theorem no_zero_return (n : ℕ) :
    (quadraticMap (param 0))^[n+1] 0 ≠ 0 := by
  obtain ⟨b,_,he⟩ := real_iterate n
  rw [iterate_succ_apply',he,quadraticMap,param,cardioidParam,turn_jet.2.1]
  have h : (0:ℝ) < b^2+1/4 := by positivity
  convert ofReal_ne_zero.mpr h.ne' using 1
  push_cast;ring

theorem locally_simple {c y z : ℂ → ℂ}
    (hc : ContinuousAt c 0) (hy : ContinuousAt y 0) (hz : ContinuousAt z 0)
    (h₀ : c 0 = param 0) (he : y 0 = z 0)
    (hh : (quadraticMap (c 0))^[n] (y 0) = 0) :
    ∀ᶠ a : ℂ in 𝓝 0, (quadraticMap (c a))^[n] (y a) =
      (quadraticMap (c a))^[n] (z a) → y a = z a := by
  induction n generalizing y z with
  | zero => exact Eventually.of_forall fun _ h => h
  | succ n ih =>
    have hn : y 0 ≠ 0 := by
      intro h;rw [h,h₀] at hh
      exact no_zero_return n hh
    have hu : y 0 + z 0 ≠ 0 := by rw [← he,← two_mul];exact mul_ne_zero (by norm_num) hn
    rw [iterate_succ_apply] at hh
    have hm := ih (y := fun a => quadraticMap (c a) (y a))
      (z := fun a => quadraticMap (c a) (z a))
      (by unfold quadraticMap;fun_prop) (by unfold quadraticMap;fun_prop) (by rw [he]) hh
    filter_upwards [hm,(hy.add hz).eventually (eventually_ne_nhds hu)] with a ha hu' h
    rw [iterate_succ_apply,iterate_succ_apply] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (ha h)) with h'|h'
    · exact h'
    · exact False.elim (hu' (by simp [h']))

theorem seed_reflect (hu : u ∈ X) (hv : v ∈ X) (he : v = conj u)
    (hx : u^2 = -8/27) (n : ℕ) :
    ∀ᶠ a : ℂ in 𝓝 0, seed n v (reflected a) = conj (seed n u a) := by
  have hc : ContinuousAt param 0 := by unfold param cardioidParam turn;fun_prop
  have h₀ : v^2 = -8/27 := by rw [he,← map_pow,hx];simp [map_ofNat]
  have hs : (quadraticMap (param 0))^[n] (seed n v 0) = 0 := by
    rw [(seed_iter hv n).self_of_nhds,h₀];ring
  have hh := locally_simple (n := n) (c := param ∘ reflected) (y := seed n v ∘ reflected)
    (z := fun a => conj (seed n u a))
    ((by rwa [reflected_zero] : ContinuousAt param (reflected 0)).comp reflected_cont)
    ((by rw [reflected_zero];exact seed_cont hv n :
      ContinuousAt (seed n v) (reflected 0)).comp reflected_cont)
    (seed_cont hu n).star (by simp [reflected_zero]) (by
      simp only [comp_apply,reflected_zero];exact seed_initial hu hv he n)
    (by simpa only [comp_apply,reflected_zero] using hs)
  have ht := reflected_cont.eventually
    (show ∀ᶠ a in 𝓝 (reflected 0), _ by rw [reflected_zero];exact seed_iter hv n)
  filter_upwards [hh,ht,seed_iter hu n,reflection] with a ha ha' hb h'
  apply ha
  have hc' : Semiconj (conj : ℂ → ℂ) (quadraticMap (param a))
      (quadraticMap (param (reflected a))) := by
    intro w
    simp [quadraticMap,h'.1]
  simp only [comp_apply,← (hc'.iterate_right n) (seed n u a),ha',hb,h₀,hx]
  norm_num

end LeanLibrary.CuspMirror
