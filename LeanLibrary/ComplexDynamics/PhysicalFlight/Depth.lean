module

public import LeanLibrary.ComplexDynamics.PhysicalFlight.Normalize

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Result

/-! A fixed height cutoff works for arbitrarily large fixed return depths. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalFlight

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem extend_back (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (b : Bridge h a D W N n w z) (m : ℕ) (hl : (m:ℝ) ≤ z.re) :
    Bridge h a D W N (n+m) w (z-m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.cast_succ] at hl
    have hc := pad p hn (ih (by linarith)) (by
      simp only [wide,mem_ofPred_eq,sub_re,natCast_re,one_re]
      constructor <;> linarith [b.right.2,Nat.cast_nonneg (α := ℝ) m])
    rw [Nat.cast_succ,← sub_sub]
    exact hc

def entry (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (W : ℂ → ℂ) (N n : ℕ) (t w : ℂ) :=
  start h a D W N n (w+t) - t

theorem entry_regular (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (b : Bridge h a D W N n (w+t) z) :
    AnalyticAt ℂ (entry h a D W N n t) w ∧ deriv (entry h a D W N n t) w ≠ 0 := by
  have hc : AnalyticAt ℂ (fun u : ℂ => u+t) w := analyticAt_id.add analyticAt_const
  refine ⟨((start_analytic p hn b).comp (f := fun u => u+t) hc).sub analyticAt_const,?_⟩
  have hd := ((start_analytic p hn b).differentiableAt.hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const t)).sub_const t
  rw [mul_one] at hd
  exact hd.deriv.symm ▸ start_regular p hn b

theorem entry_pad (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (he : eligible D r N n (w+t))
    {l : ℕ} (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) :
    entry h a D W N l t w = entry h a D W N n t w - (↑(l-n) : ℂ) ∧
    Bridge h a D W N l (w+t) (start h a D W N l (w+t)) := by
  obtain ⟨hb,hl,_,_⟩ := high_start p hn win he
  have hL : ((l-n:ℕ):ℝ) ≤ l := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc := extend_back p hn hb (l-n) (by
    linarith [Nat.cast_nonneg (α := ℝ) l,win.budget,tolerance_pos])
  rw [Nat.add_sub_of_le hm] at hc
  have hx := start_eq p hn hc
  unfold entry
  rw [hx,sub_right_comm]
  exact ⟨rfl,hc⟩

theorem deep_return (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a) (win : HighTransit.Window a D r N n)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (e : Room a t B r)
    (hw : w ∈ band B) (hf : cutoff ≤ |w.im|) (he : eligible D r N n (w+t))
    {l : ℕ} (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) :
    let z := entry h a D W N l t w
    z ∈ rightBand a (r+l) B ∧ Trip h a l (U z) (U w) := by
  obtain ⟨hl,hh⟩ := entry_pad p hn win he hm ht
  have hc : entry h a D W N n t w ∈ rightBand a r B :=
    (at_height p hn hv win d e hw hf he).1
  have hz : entry h a D W N l t w ∈ rightBand a (r+l) B := by
    rw [hl]
    unfold rightBand
    simp only [mem_ofPred_eq,sub_re,natCast_re]
    constructor <;> linarith [hc.1,hc.2,Nat.cast_nonneg (α := ℝ) (l-n),
      (Nat.cast_le.mpr (Nat.sub_le l n) : ((l-n:ℕ):ℝ) ≤ l)]
  have hu : cutoff ≤ (entry h a D W N l t w).re := by
    linarith [hz.1,e.large,norm_nonneg t,Nat.cast_nonneg (α := ℝ) l,
      show 0 < cutoff by norm_num [cutoff]]
  have hy : entry h a D W N l t w ∈ band B :=
    ⟨(show 1 ≤ cutoff by norm_num [cutoff]).trans hu,by linarith [hz.2]⟩
  exact ⟨hz,shorten p hv d hw hf hy hu (by rw [entry,sub_add_cancel]; exact hh)⟩

end LeanLibrary.PhysicalFlight
