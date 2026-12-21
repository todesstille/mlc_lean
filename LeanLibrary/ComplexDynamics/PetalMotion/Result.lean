module

public import LeanLibrary.ComplexDynamics.PetalMotion.Bands

/-! Holomorphic motion of the inverse petal, including both boundaries and the critical vertex. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalMotion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.PetalExtension LeanLibrary.MovingMark
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S T : Set ℂ} {H L E K : ℂ → ℂ → ℂ} {A v₀ : ℂ → ℂ} {p q : ℂ}
variable {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {D' : ℂ → Set ℂ}

/-- It suffices to vary the principal inverse on its fixed slit disk and
at the critical value. No motion of the full input domains is required. -/
structure Family (H : ℂ → ℂ → ℂ) (D' : ℂ → Set ℂ) (K : ℂ → ℂ → ℂ) (S : Set ℂ) : Prop
    extends Base H S where
  branches : ∀ p ∈ S, Principal (H p) (D' p) (K p)
  along : ∀ Y : ℂ → ℂ, MapsTo Y S CriticalInverse.window → AnalyticOnNhd ℂ Y S →
    AnalyticOnNhd ℂ (fun p => K p (Y p)) S
  vertex : AnalyticOnNhd ℂ (fun p => K p criticalValue) S

theorem fixed_family (h : Principal f T G) (ho : IsOpen S) :
    Family (fun _ => f) (fun _ => T) (fun _ => G) S := by
  refine ⟨⟨ho,fun _ _ => h.based.base,?_⟩,fun _ _ => h,?_,fun _ _ => analyticAt_const⟩
  · intro p hp
    exact ((base_data h.based.base).analytic _ hp.2).comp (f := Prod.snd) analyticAt_snd
  · exact fun Y hm ha _ hp => (h.analytic _ (hm hp)).comp (f := Y) (ha _ hp)

theorem cubic_family (h : Base H S) (hr : ∀ p ∈ S, Represents (H p) (K p))
    (hk : AnalyticOnNhd ℂ (uncurry K) (S ×ˢ domainV)) :
    Family H (fun p => K p '' domainV) (fun p => K p ∘ cubic) S := by
  refine ⟨h,fun _ hp => principal_cubic (hr _ hp),?_,?_⟩
  · intro Y hm ha p hp
    have hu := (cubic_analytic _ (hm hp).1).comp (ha p hp)
    exact (hk _ ⟨hp,cubic_mem (hm hp)⟩).comp (analyticAt_id.prod hu)
  · intro p hp
    simp only [comp_apply,cubic_value]
    exact (hk _ ⟨hp,source_mem⟩).comp (f := fun z => (z,sourcePoint))
      (analyticAt_id.prod analyticAt_const)

theorem Family.extension (h : Family H D' K S) (ha : AnalyticOnNhd ℂ A S)
    (hu : ∀ p ∈ S, Clear (H p) (A p) B (E p))
    (he : ∀ z ∈ band B, AnalyticOnNhd ℂ (fun p => E p z) S)
    (hw : w ∈ closedStrip (B-1)) :
    AnalyticOnNhd ℂ (fun p => extend (A p) (K p) (E p) w) S := by
  rcases le_or_gt 1 w.re with hr|hr
  · simp only [right_value hr];exact he _ (to_band hw hr)
  have hc : AnalyticOnNhd ℂ (fun p => K p (E p (w+1))) S := by
    by_cases hn : w = 0
    · subst w
      intro p hp
      apply (h.vertex _ hp).congr
      filter_upwards [h.domain.mem_nhds hp] with q hq
      rw [zero_add,(hu q hq).mark]
    exact h.along _ (fun _ hp => left_window (hu _ hp) hw hr hn) (he _ (successor hw))
  simp only [left_value hr]
  intro p hp
  exact (hc p hp).div ((turn_jet.1 _ (mem_univ _)).comp (ha p hp)) (turn_ne _)

/-- The horizontal budget C and the angle threshold are common to all
families. The width W may be any fixed real number affordable at every
parameter. The conclusion includes the critical point at w = 0. -/
theorem moving_petals :
    ∃ C > 0, ∃ r > 0, ∀ {H D' K S A W}, Family H D' K S → AnalyticOnNhd ℂ A S →
      2 ≤ W → (∀ p ∈ S, Positive (A p) r ∧ W+C ≤ (A p)⁻¹.re) →
      ∃ V : ℂ → ℂ → ℂ, (∀ w ∈ closedStrip W, AnalyticOnNhd ℂ (fun p => V p w) S) ∧
        ∀ p ∈ S, ∃ P : LeanLibrary.FatouStrip.PetalData (twist (H p) (turn (A p)))
          (PetalExtension.source (D' p) (A p)),
          P.width = W ∧ P.inv = V p ∧ Realized (H p) (D' p) (A p) P := by
  obtain ⟨C,hC,r,hr,hg⟩ := moving_bands
  refine ⟨C+1,by positivity,r,hr,?_⟩
  intro H D' K S A W h ha hw hh
  obtain ⟨E,hu,he⟩ := hg h.toBase ha (by linarith : 3 ≤ W+1)
    (fun p hp => ⟨(hh p hp).1,by linarith [(hh p hp).2]⟩)
  refine ⟨fun p => extend (A p) (K p) (E p),?_,?_⟩
  · intro w hz
    exact h.extension ha hu he (by rwa [add_sub_cancel_right])
  · intro p hp
    obtain ⟨P,hP,hi,hr'⟩ := realize (hu p hp) (h.branches p hp)
    exact ⟨P,hP.trans (add_sub_cancel_right _ _),hi,hr'⟩

end LeanLibrary.PetalMotion
