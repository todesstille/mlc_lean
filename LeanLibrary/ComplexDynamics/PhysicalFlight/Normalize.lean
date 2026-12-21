module

public import LeanLibrary.ComplexDynamics.PhysicalFlight.Trip

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Result

/-! Removing the auxiliary steps introduced by the critical normalization. -/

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

/-- A fixed cutoff sufficient to put every tracked point in the univalence disk. -/
def cutoff : ℝ := 10^8

theorem far_small (d : Transport h Z a t (projected h a W N) U N m B ε)
    (hw : w ∈ band B) (hf : cutoff ≤ w.re ∨ cutoff ≤ |w.im|) :
    Trip h a m (U w) (projected h a W N (w+t)) := by
  refine ⟨by rw [add_comm];exact d.image _ hw,?_⟩
  intro i hi
  have hn : cutoff ≤ ‖w+(i:ℂ)‖ := by
    rcases hf with hr|hv
    · refine le_trans ?_ (Complex.re_le_norm _)
      simp only [add_re,natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · refine hv.trans (le_trans ?_ (abs_im_le_norm _))
      simp
  have hm := (d.model.ends _ (nat_target hw.1 i)).2
  have hl := mul_le_mul_of_nonneg_left hn (norm_nonneg (Z (w+i)))
  have ht := (d.tracks w hw i hi).trans_le d.accuracy
  unfold localDisk
  rw [mem_ball_zero_iff]
  unfold allowance rad at ht
  unfold QuantitativeInverse.radius
  unfold cutoff at hl
  linarith [norm_nonneg (Z (w+i)),
    norm_le_norm_sub_add ((twist h (turn a))^[i] (U w)) (Z (w+i))]

structure Room (a t : ℂ) (B r : ℝ) : Prop where
  large : cutoff+‖t‖ ≤ r
  margin : a⁻¹.re+‖t‖+2 ≤ B+r

def rightBand (a : ℂ) (r B : ℝ) : Set ℂ :=
  {z | a⁻¹.re-5003*r ≤ z.re ∧ z.re+2 ≤ B}

theorem right_large (win : HighTransit.Window a D r N n) (e : Room a t B r)
    (hz : z ∈ rightBand a r B) : cutoff ≤ z.re ∧ z ∈ band B := by
  have hh : cutoff ≤ z.re := by linarith [win.room,e.large,hz.1,norm_nonneg t,show 0 < cutoff by norm_num [cutoff]]
  exact ⟨hh,(show 1 ≤ cutoff by norm_num [cutoff]).trans hh,by linarith [hz.2]⟩

theorem unshift (e : Room a t B r) (hl : a⁻¹.re-5002*r ≤ z.re) (hr : z.re ≤ a⁻¹.re-r) :
    z-t ∈ rightBand a r B := by
  obtain ⟨ht,ht'⟩ := abs_le.mp (abs_re_le_norm t)
  have hc : 0 < cutoff := by norm_num [cutoff]
  unfold rightBand
  simp only [mem_ofPred_eq,sub_re]
  constructor <;> linarith [e.large,e.margin]

theorem shorten (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (projected h a W N) U N m B ε)
    (hw : w ∈ band B) (hf : cutoff ≤ |w.im|)
    (hz : z ∈ band B) (hl : cutoff ≤ z.re)
    (b : Bridge h a D W N n (w+t) (z+t)) :
    Trip h a n (U z) (U w) := by
  have hc := (far_small d hz (Or.inl hl)).join (project_bridge p hv b)
  rw [Nat.add_comm] at hc
  exact hc.cancel (far_small d hw (Or.inr hf)) p.control.input

theorem at_height (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a) (win : HighTransit.Window a D r N n)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (e : Room a t B r)
    (hw : w ∈ band B) (hf : cutoff ≤ |w.im|) (he : eligible D r N n (w+t)) :
    let z := start h a D W N n (w+t)-t
    z ∈ rightBand a r B ∧ Trip h a n (U z) (U w) := by
  obtain ⟨hb,hl,hr,_⟩ := high_start p hn win he
  have hz := unshift e hl hr
  obtain ⟨hu,hy⟩ := right_large win e hz
  exact ⟨hz,shorten p hv d hw hf hy hu (by rw [sub_add_cancel]; exact hb)⟩

end LeanLibrary.PhysicalFlight
