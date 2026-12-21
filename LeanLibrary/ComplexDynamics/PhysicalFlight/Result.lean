module

public import LeanLibrary.ComplexDynamics.PhysicalFlight.Depth

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Result

/-! Both high ends, with the height chosen before the final return depth. -/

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

variable {K H : ℝ} {l : ℕ} {E : ℂ → ℂ}

def threshold (D : ℝ) (n : ℕ) (K : ℝ) := 12*(D+2*(n:ℝ)+2)+K+cutoff

theorem sufficient (b : Band t r N n) (hw : w ∈ CubicLog.strip)
    (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (hh : threshold D n K ≤ |w.im|) :
    cutoff ≤ |w.im| ∧ eligible D r N n (w+t) := by
  have hc : 0 < cutoff := by norm_num [cutoff]
  have ht := (abs_im_le_norm t).trans hk
  unfold threshold at hh
  have hi : (index N (w+t):ℝ) ≤ (⌊(w+t).re⌋₊:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  rw [add_re] at hi
  refine ⟨by linarith [abs_nonneg t.im,Nat.cast_nonneg (α := ℝ) n],?_,?_,?_⟩
  · simp only [wide,mem_ofPred_eq,add_re]
    constructor <;> linarith [hw.1,hw.2,b.left,b.right]
  · linarith [b.depth,hw.2,Nat.floor_le (by linarith [hw.1,b.left] : 0 ≤ w.re+t.re)]
  rw [add_im]
  have h := abs_sub (w.im+t.im) t.im
  rw [add_sub_cancel_right] at h
  linarith

structure High (h : ℂ → ℂ) (a : ℂ) (U E : ℂ → ℂ) (B r H : ℝ) (l : ℕ) : Prop where
  position : ∀ w ∈ CubicLog.strip, H ≤ |w.im| → E w ∈ rightBand a r B
  orbit : ∀ w ∈ CubicLog.strip, H ≤ |w.im| → Trip h a l (U (E w)) (U w)
  germ : ∀ w ∈ CubicLog.strip, H ≤ |w.im| → AnalyticAt ℂ E w ∧ deriv E w ≠ 0
  next : ∀ w ∈ CubicLog.strip, H ≤ |w.im| → w+1 ∈ CubicLog.strip → E (w+1) = E w + 1

theorem both_ends (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a) (win : HighTransit.Window a D r N n)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (e : Room a t B r)
    (b : Band t r N n) (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (hB : 2 ≤ B)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) :
    High h a U (entry h a D W N l t) B (r+l) (threshold D n K) l := by
  have hr {w : ℂ} (hw : w ∈ CubicLog.strip) (hh : threshold D n K ≤ |w.im|) :=
    deep_return p hn hv win d e (show w ∈ band B from ⟨hw.1,hw.2.trans hB⟩)
      (sufficient b hw hD hk hh).1 (sufficient b hw hD hk hh).2 hm ht
  refine ⟨fun _ hw hh => (hr hw hh).1,fun _ hw hh => (hr hw hh).2,?_,?_⟩
  · intro w hw hh
    exact entry_regular p hn (entry_pad p hn win (sufficient b hw hD hk hh).2 hm ht).2
  intro w hw hh hw'
  have he := (sufficient b hw hD hk hh).2
  have he' := (sufficient b hw' hD hk (by simpa using hh)).2
  rw [(entry_pad p hn win he' hm ht).1,(entry_pad p hn win he hm ht).1]
  have hx : w+1+t = w+t+1 := add_right_comm _ _ _
  unfold entry
  rw [hx,high_add p hn win he (hx ▸ he'.1)]
  ring

theorem projected_tail (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (b : Band t r N n)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) (hs : Sign s)
    (he : ∀ w ∈ CubicLog.strip, H ≤ s.re*w.im →
      Q .a w = criticalValue * cylinder s (entry h a D W N l t w)) :
    Tail h a D W N n t s Q := by
  filter_upwards [eventually_ge_atTop H,b.high hs D] with h' hh hb x hx
  rw [he _ (level_strip hs h' hx) (by rw [(parts hs h' x).2];exact hh)]
  rw [(entry_pad p hn win (hb x hx) hm ht).1]
  exact congrArg (criticalValue * ·) ((cylinder_eq hs).mpr (Or.inl ⟨l-n,rfl⟩))

end LeanLibrary.PhysicalFlight
