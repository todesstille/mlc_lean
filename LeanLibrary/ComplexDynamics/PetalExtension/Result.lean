module

public import LeanLibrary.ComplexDynamics.PetalExtension.Build

/-! A long marked Fatou petal in the original domain, with both boundary lines. -/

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

/-- Additional geometric data kept beyond the open-strip interface.
The inverse is defined continuously on both closed boundary lines,
and the vertex maps to the simple critical point. -/
structure Realized (f : ℂ → ℂ) (S : Set ℂ) (a : ℂ)
    (P : FatouStrip.PetalData (twist f (turn a)) (source S a)) : Prop where
  width : 2 ≤ P.width
  image : P.region = P.inv '' FatouStrip.band P.width
  domain : MapsTo P.inv (closedStrip P.width) (source S a)
  omits : MapsTo P.inv (closedStrip P.width) (punctures (fixedPt f a))
  continuous : ContinuousOn P.inv (closedStrip P.width)
  analytic : ∀ w ∈ closedStrip P.width, w ≠ 0 → AnalyticAt ℂ P.inv w
  injective : InjOn P.inv (closedStrip P.width)
  abel : ∀ z ∈ closedStrip P.width, ∀ w ∈ closedStrip P.width,
    twist f (turn a) (P.inv z) = P.inv w ↔ z+1 = w
  mark : P.inv 1 = criticalValue
  critical : deriv (twist f (turn a)) (P.inv 0) = 0
  simple : deriv (deriv (twist f (turn a))) (P.inv 0) ≠ 0
  ends : ∀ {l : Filter ℂ}, (∀ᶠ z in l, z ∈ closedStrip P.width) →
    (Tendsto im l atTop → Tendsto P.inv l (𝓝 0)) ∧
    (Tendsto im l atBot → Tendsto P.inv l (𝓝 (fixedPt f a)))

theorem realize (h : Clear f a B U) (p : Principal f S G) :
    ∃ P : FatouStrip.PetalData (twist f (turn a)) (source S a),
      P.width = B-1 ∧ P.inv = extend a G U ∧ Realized f S a P := by
  have ha : AnalyticOnNhd ℂ (extend a G U) (FatouStrip.band (B-1)) := by
    intro w hw
    apply analytic h p (interior_le _ hw)
    intro he
    have hh : 0 < w.re := hw.1
    rw [he,zero_re] at hh
    exact lt_irrefl _ hh
  obtain ⟨P,hB,hi,hr⟩ := build_petal (V := extend a G U)
    (S := source S a) (f := twist f (turn a)) (by linarith [h.room] : 1 < B-1)
    (fun _ hw => domain h p hw) (twist_analytic p.based) (origin_fixed p.based.base _).1
    (continuous h p) ha (univalent h p) (fun _ hw => (avoids h p hw).1) (mark h)
    (fun _ hz _ hw => abel h p hz hw)
  refine ⟨P,hB,hi,?_⟩
  have hc := twist_simple p a
  rw [← vertex (G := G) h] at hc
  constructor
  · rw [hB];linarith [h.room]
  · rw [hB,hi,hr]
  · rw [hB,hi];exact fun _ hw => domain h p hw
  · rw [hB,hi];exact fun _ hw => avoids h p hw
  · rw [hB,hi];exact continuous h p
  · rw [hB,hi];exact fun _ hw => analytic h p hw
  · rw [hB,hi];exact univalent h p
  · rw [hB,hi];exact fun _ hz _ hw => abel h p hz hw
  · rw [hi];exact mark h
  · rw [hi];exact hc.1
  · rw [hi];exact hc.2
  · rw [hi,hB];exact fun hl => ends h p hl

/-- Uniform additive loss, independent of the requested minimum width,
for all base maps in the closed positive sector. -/
theorem long_petal :
    ∃ C > 0, ∀ M : ℝ, ∃ r > 0, ∀ {f S}, Based f S →
      ∀ a ∈ ball (0:ℂ) r, a ≠ 0 → |a.im| ≤ a.re →
      ∃ P : FatouStrip.PetalData (twist f (turn a)) (source S a),
        P.width = a⁻¹.re - C ∧ M ≤ P.width ∧ Realized f S a P := by
  obtain ⟨C,hC,h⟩ := clear_bands
  refine ⟨C+1,by positivity,fun M => ?_⟩
  obtain ⟨r,hr,hg⟩ := h (M+1)
  refine ⟨r,hr,?_⟩
  intro f S hf a ha hn hw
  obtain ⟨hm,U,hU⟩ := hg f hf.base a ha hn hw
  obtain ⟨G,hG⟩ := principal_exists hf
  obtain ⟨P,hP,_,hp⟩ := realize hU hG
  exact ⟨P,by linarith,by linarith,hp⟩

end LeanLibrary.PetalExtension
