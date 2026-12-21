module

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Recognition

/-! Exact normalization, injectivity and the full one-step equivalence after transport. -/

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

/-- A pullback of a long transit chart by n actual iterates. -/
structure Transport (f Z : ℂ → ℂ) (a t : ℂ) (Y U : ℂ → ℂ)
    (N n : ℕ) (B ε : ℝ) : Prop where
  base : f ∈ baseClass
  model : Reference f Z
  angle : ‖turn a-1‖ < allowance
  accuracy : ε ≤ allowance
  analytic : AnalyticOnNhd ℂ U (band B)
  inside : ∀ w ∈ band B, t+w ∈ wide N
  image : ∀ w ∈ band B, (twist f (turn a))^[n] (U w) = Y (t+w)
  tracks : ∀ w ∈ band B, Tracks f Z (turn a) ε n w (U w)

variable (d : Transport f Z a t Y U N n B ε) (l : Long f a D N X Y)

include d in
theorem Transport.close (hw : w ∈ band B) : ‖U w - Z w‖ < ε := by
  simpa only [iterate_zero_apply,Nat.cast_zero,add_zero] using (d.tracks w hw) 0 (Nat.zero_le _)

include d in
theorem Transport.near (hw : w ∈ band B) : ‖turn a * U w‖ ≤ 1/5 :=
  (d.model.safe _ hw.1).near (rotated (d.model.safe _ hw.1) d.angle
    ((d.close hw).trans_le d.accuracy))

include d l in
theorem Transport.injective : InjOn U (band B) := by
  intro z hz w hw he
  apply add_left_cancel (a := t)
  apply l.univalent (d.inside _ hz) (d.inside _ hw)
  rw [← d.image _ hz,← d.image _ hw,he]

include d l in
theorem Transport.abel (hz : z ∈ band B) (hw : w ∈ band B) :
    twist f (turn a) (U z) = U w ↔ z+1 = w := by
  have he : (twist f (turn a))^[n] (twist f (turn a) (U z)) =
      (twist f (turn a))^[n] (U w) ↔ z+1 = w := by
    rw [← iterate_succ_apply,iterate_succ_apply',d.image _ hz,d.image _ hw,
      l.abel _ (d.inside _ hz) _ (d.inside _ hw),add_assoc,add_right_inj]
  refine ⟨fun h => he.mp (congrArg _ h),fun h => ?_⟩
  have ht := he.mpr h
  subst w
  exact recognize d.base d.model d.angle hw.1 (follows_shift (d.tracks _ hz) d.accuracy)
    (follows (d.tracks _ hw) d.accuracy) ht

include d in
theorem Transport.avoids_fixed (hw : w ∈ band B) (hx : twist f (turn a) x = x)
    (hne : Y (t+w) ≠ x) : U w ≠ x := by
  intro he
  exact hne ((d.image _ hw).symm.trans (by rw [he,iterate_fixed hx]))

theorem second_fixed (p : Input f a) : twist f (turn a) (fixedPt f a) = fixedPt f a := by
  have hn := (window_bounds p.window_mem).1
  have hs := source_data p.base p.window_mem
  exact sigma_fixed p.base hn hs (sigma_germ hs hn).2

include d l in
theorem Transport.avoids (p : Input f a) : MapsTo U (band B) (punctures (fixedPt f a)) := by
  intro w hw
  obtain ⟨h0,h1⟩ := l.avoids (d.inside _ hw)
  exact ⟨d.avoids_fixed hw (origin_fixed p.base _).1 h0,d.avoids_fixed hw (second_fixed p) h1⟩

theorem critical_follows (h : Reference f Z)
    (hs : ∀ i ≤ n, ‖orbit f a i - post f i‖ < allowance) :
    Follows f Z (turn a) n 1 criticalValue := by
  intro i hi
  rw [old_sample h.toParametrization]
  exact hs i hi.le

theorem exact_mark (d : Transport f Z a t Y U N (J+1) B ε) (l : Long f a D N X Y)
    (m : Mark f a Y N J t) (hn : J+1 ≤ N) (hb : 1 ≤ B)
    (hs : ∀ i ≤ J+1, ‖orbit f a i - post f i‖ < allowance) : U 1 = criticalValue := by
  have hm : (1:ℂ) ∈ band B := ⟨LeanLibrary.AttractingSector.one_mem,by simpa using hb⟩
  refine recognize d.base d.model d.angle hm.1
    (follows (d.tracks _ hm) d.accuracy) (critical_follows d.model hs) ?_
  rw [d.image _ hm]
  simpa only [Nat.cast_one,orbit,post] using long_sample (n := 1) l m hn

end LeanLibrary.NormalizedTransit
