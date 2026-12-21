module

public import LeanLibrary.ComplexDynamics.PhysicalFlight.Result

/-! Detecting exact integer shifts in a single long petal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PerturbedAtlas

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

/-- Room on both sides for comparison of two representatives. -/
def innerBand (B : ℝ) : Set ℂ := {z | 3 ≤ z.re ∧ z.re+2 ≤ B}

theorem inside (hz : z ∈ innerBand B) : z ∈ band B :=
  ⟨by change 1 ≤ z.re;linarith [hz.1],by linarith [hz.2]⟩

theorem iterate (d : NormalizedTransit.Normalized h a B U)
    (hz : z ∈ band B) (hn : z.re+n ≤ B) :
    (twist h (turn a))^[n] (U z) = U (z+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hm : z.re+n ≤ B := by linarith
    have h₁ : z+(n:ℂ) ∈ band B :=
      ⟨nat_target hz.1 _,by simpa only [add_re,natCast_re] using hm⟩
    have h₂ : z+((n+1:ℕ):ℂ) ∈ band B :=
      ⟨nat_target hz.1 _,by simpa only [add_re,natCast_re,one_re,Nat.cast_succ] using hn⟩
    rw [iterate_succ_apply',ih hm,d.abel _ h₁ _ h₂,Nat.cast_succ,add_assoc]

theorem time_shift (d : NormalizedTransit.Normalized h a B U)
    (hw : w ∈ CubicLog.strip) (hv : v ∈ CubicLog.strip)
    (hx : x ∈ innerBand B) (hy : y ∈ innerBand B)
    (hf : (twist h (turn a))^[n] (U x) = U w)
    (hg : (twist h (turn a))^[n] (U y) = U v)
    (he : x = y - (m:ℂ)) : v = w+m := by
  have he' : x+(m:ℂ) = y := eq_sub_iff_add_eq.mp he
  have ht := congrArg Complex.re he'
  rw [add_re,natCast_re] at ht
  have hx' : x.re+m ≤ B := by linarith [hy.2]
  have hw' : w.re+m ≤ B := by linarith [hw.2,hx.1]
  have hb : w ∈ band B := ⟨hw.1,by linarith [hw.2,hx.1,hx.2]⟩
  apply d.univalent (show v ∈ band B from ⟨hv.1,by linarith [hv.2,hx.1,hx.2]⟩)
    (show w+(m:ℂ) ∈ band B from ⟨nat_target hw.1 _,by simpa only [add_re,natCast_re] using hw'⟩)
  rw [← iterate d hb hw',← hf,← iterate_add_apply,Nat.add_comm,iterate_add_apply,
    iterate d (inside hx) hx',he',hg]

/-- The matching data are required only at equal times and at adjacent ends. -/
structure Patch (h : ℂ → ℂ) (a s : ℂ) (U : ℂ → ℂ) (B : ℝ) (n : ℕ)
    (S : Label → Set ℂ) (E : Label → ℂ → ℂ) : Prop where
  range : ∀ i w, w ∈ S i → E i w ∈ innerBand B
  returns : ∀ i w, w ∈ S i → (twist h (turn a))^[n] (U (E i w)) = U w
  continuous : ∀ i, ContinuousOn (E i) (S i)
  analytic : ∀ i w, w ∈ S i → w ≠ 1 → w ≠ 2 → AnalyticWithinAt ℂ (E i) (S i) w
  same : ∀ i j w, w ∈ S i → w ∈ S j → (E i w = E j w ↔ Same i j w)
  across : ∀ i j w, w ∈ S i → w+1 ∈ S j → (E i w + 1 = E j (w+1) ↔ Across s i j w)

theorem Patch.shifts (p : Patch h a s U B n (cell s) E)
    (d : NormalizedTransit.Normalized h a B U)
    (hw : w ∈ cell s i) (hv : v ∈ cell s j) :
    (∃ m : ℕ, E i w = E j v - m) ↔
    (v = w ∧ Same i j w) ∨ (v = w+1 ∧ Across s i j w) := by
  constructor
  · rintro ⟨m,he⟩
    have hu := time_shift d hw.1 hv.1 (p.range _ _ hw) (p.range _ _ hv)
      (p.returns _ _ hw) (p.returns _ _ hv) he
    have ht := congrArg Complex.re hu
    rw [add_re,natCast_re] at ht
    have hm : (m:ℝ) ≤ 1 := by linarith [hw.1.1,hv.1.2]
    have hn : m ≤ 1 := by exact_mod_cast hm
    interval_cases m
    · simp only [Nat.cast_zero,add_zero,sub_zero] at hu he
      subst v
      exact Or.inl ⟨rfl,(p.same _ _ _ hw hv).mp he⟩
    · simp only [Nat.cast_one] at hu he
      subst v
      exact Or.inr ⟨rfl,(p.across _ _ _ hw hv).mp (eq_sub_iff_add_eq.mp he)⟩
  · rintro (⟨rfl,hs⟩|⟨rfl,hs⟩)
    · exact ⟨0,by simpa using (p.same _ _ _ hw hv).mpr hs⟩
    · exact ⟨1,by simpa using eq_sub_iff_add_eq.mpr ((p.across _ _ _ hw hv).mpr hs)⟩

theorem Patch.equal (p : Patch h a s U B n (cell s) E)
    (d : NormalizedTransit.Normalized h a B U) (hs : Sign s)
    (hw : w ∈ cell s i) (hv : v ∈ cell s j) (hi : panel s i w ∈ collar)
    (hj : panel s j v ∈ collar) :
    cylinder s (E i w) = cylinder s (E j v) ↔ panel s i w = panel s j v := by
  rw [cylinder_eq hs,p.shifts d hw hv,p.shifts d hv hw,
    across_symm hs hw.1 hv.1 _ _ (ModelCollar.avoids hi) (ModelCollar.avoids hj)]
  unfold Identified
  have he : w = v ∧ Same j i v ↔ v = w ∧ Same i j w := by
    by_cases h : w = v
    · subst v;rw [← p.same j i _ hv hw,← p.same i j _ hw hv,eq_comm (a := E j w)]
    simp [h,Ne.symm h]
  rw [he];tauto

end LeanLibrary.PerturbedAtlas
