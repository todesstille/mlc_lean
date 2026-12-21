module

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Boundary

/-! A marked inverse Fatou coordinate over a closed vertical band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizedTransit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- Closed bands retain both boundary lines, where analyticity means
analyticity in a full neighborhood of each point. -/
structure Normalized (f : ℂ → ℂ) (a : ℂ) (B : ℝ) (U : ℂ → ℂ) : Prop where
  width : 1 ≤ B
  analytic : AnalyticOnNhd ℂ U (band B)
  regular : ∀ w ∈ band B, deriv U w ≠ 0
  univalent : InjOn U (band B)
  mark : U 1 = criticalValue
  small : ∀ w ∈ band B, ‖turn a * U w‖ ≤ 1/5
  avoids : MapsTo U (band B) (punctures (fixedPt f a))
  abel : ∀ z ∈ band B, ∀ w ∈ band B, twist f (turn a) (U z) = U w ↔ z+1 = w
  ends : ∀ {l : Filter ℂ}, (∀ᶠ z in l, z ∈ band B) →
    (Tendsto im l atTop → Tendsto U l (𝓝 0)) ∧
    (Tendsto im l atBot → Tendsto U l (𝓝 (fixedPt f a)))

theorem normalize_transport (d : Transport f Z a t Y U N (J+1) B ε) (l : Long f a D N X Y)
    (m : Mark f a Y N J t) (p : Input f a) (hn : J+1 ≤ N) (hb : 1 ≤ B)
    (hs : ∀ i ≤ J+1, ‖orbit f a i - post f i‖ < allowance)
    (hu : ‖fixedPt f a‖ < allowance/2) : Normalized f a B U :=
  ⟨hb,d.analytic,fun _ hw => d.regular l hw,d.injective l,exact_mark d l m hn hb hs,
    fun _ hw => d.near hw,d.avoids l p,fun _ hz _ hw => d.abel l hz hw,
    fun hl => d.ends p l hu hl⟩

theorem transport_exists (h : Reference f Z) (l : Long f a D N X Y)
    (m : Mark f a Y N J t) (p : Input f a) (he : 0 < ε) (he' : ε ≤ allowance)
    (hb : B ≤ N+1-(J:ℝ)) (ht : ‖turn a-1‖ < budget ε (J+1))
    (hc : ∀ w ∈ band B, ‖delta Y Z t J w‖ < budget ε (J+1)) :
    ∃ U, Transport f Z a t Y U N (J+1) B ε := by
  have hw (w) (hm : w ∈ band B) : t+w ∈ wide N := by
    have hu : 1 ≤ w.re := hm.1
    exact inside m (zero_le_one.trans hu) (by linarith [hm.2])
  have ha : AnalyticOnNhd ℂ (fun w => Y (t+w)) (band B) := fun w hm =>
    (l.analytic _ (hw w hm)).comp (f := fun z => t+z) (analyticAt_const.add analyticAt_id)
  obtain ⟨U,hU,hg⟩ := pullback p.base h (show band B ⊆ target from fun _ hz => hz.1)
    he (J+1) ht ha (by
      intro w hm
      rw [show w+((J+1:ℕ):ℂ) = 1+J+w by push_cast;ring]
      exact hc w hm)
  exact ⟨U,p.base,h,ht.trans_le ((budget_bounds he (J+1)).2.trans he'),he',hU,hw,
    fun _ hm => (hg _ hm).1,fun _ hm => (hg _ hm).2⟩

theorem turn_small (he : 0 < ε) : ∃ r > 0, ∀ a ∈ ball (0:ℂ) r, ‖turn a-1‖ < ε := by
  obtain ⟨r,hr,hg⟩ := Metric.continuousAt_iff.mp
    (turn_jet.1 0 (mem_univ _)).continuousAt ε he
  exact ⟨r,hr,fun a ha => by simpa [turn_jet.2.1,dist_eq_norm] using hg (mem_ball.mp ha)⟩

end LeanLibrary.NormalizedTransit
