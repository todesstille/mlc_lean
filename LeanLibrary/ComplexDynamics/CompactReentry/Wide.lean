module

public import LeanLibrary.ComplexDynamics.CompactReentry.Sheet

/-! Matching the lifted long chart to the marked physical inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactReentry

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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem along_wide (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (hm : z+(m:ℂ) ∈ wide N) :
    Flight h a D m (extended h a W N z) (extended h a W N (z+m)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    refine ⟨rfl,?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact p.wide_inside hn hz
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc] at hm ⊢
    have hu : z+(m:ℂ) ∈ wide N := by
      have hh := hm.2
      rw [add_re,one_re] at hh
      exact ⟨by rw [add_re,natCast_re];linarith [hz.1,Nat.cast_nonneg (α := ℝ) m],by linarith⟩
    have he := ih hu
    have hl := p.wide_lift hu hm
    have h' : (liftMap h a)^[m+1] (extended h a W N z) = extended h a W N (z+m+1) := by
      rw [iterate_succ_apply',he.end_eq,hl]
    refine ⟨h',?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hh
    · rw [h'];exact p.wide_inside hn hm
    exact he.stays _ (by omega)

theorem read_back (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (projected h a W N) U N m B ε)
    (hz : z ∈ wide N) (hw : w ∈ innerBand B) (hf : cutoff ≤ w.re) (he : w+t = z+m) :
    U w = projected h a W N z := by
  have hm := far_small d (PerturbedAtlas.inside hw) (Or.inl hf)
  rw [he] at hm
  have hc := d.inside _ (PerturbedAtlas.inside hw)
  rw [add_comm,he] at hc
  exact hm.unique (project_flight p hv (along_wide p hn hz hc)) p.control.input

structure Space (a t : ℂ) (B R r : ℝ) (N m : ℕ) : Prop where
  budget : 8*tolerance+4 ≤ r
  reserve : R+1 ≤ r
  large : cutoff+‖t‖ ≤ r
  deficit : a⁻¹.re ≤ N+r
  room : 10000*r ≤ a⁻¹.re
  interior : a⁻¹.re + m + ‖t‖ + 2 ≤ B+r

theorem at_right (q : Space a t B R r N m)
    (hl : a⁻¹.re-5002*r ≤ z.re) (hr : z.re ≤ a⁻¹.re-r) :
    z+m-t ∈ innerBand B ∧ cutoff ≤ (z+m-t).re := by
  obtain ⟨hx,hy⟩ := abs_le.mp (abs_re_le_norm t)
  have hc : 3 ≤ cutoff := by norm_num [cutoff]
  simp only [innerBand,mem_ofPred_eq,sub_re,add_re,natCast_re]
  constructor
  · constructor <;> linarith [q.interior,q.large,q.room,Nat.cast_nonneg (α := ℝ) m,norm_nonneg t]
  linarith [q.large,q.room,Nat.cast_nonneg (α := ℝ) m,norm_nonneg t]

def located (a : ℂ) (B r : ℝ) := innerBand B ∩ {z | a⁻¹.re-5003*r ≤ z.re}

theorem cover_bound (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (q : Space a t B R r N m)
    (hl : 3*r < -v.re) (hr : ‖v‖ < 50*r) :
    tau a (fixedPt h a) (a⁻¹+v) ∈ U '' located a B r := by
  let c := AbelSeam.midpoint
  have hc : c ∈ AbelSeam.strip := by norm_num [c,AbelSeam.strip,AbelSeam.midpoint]
  have hw : W c = (R:ℂ)+c := p.control.start.chart.normalized
  have hR := p.control.start.positive
  have hd : 3*r ≤ (W c-v).re := by
    rw [hw,sub_re,add_re,ofReal_re]
    linarith [(abs_le.mp (abs_re_le_norm c)).1,show ‖c‖ = 1/2 from norm_midpoint]
  have hb : ‖W c-v‖ ≤ 5000*r := by
    have hh := norm_add_le (R:ℂ) c
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R),← hw] at hh
    linarith [norm_sub_le (W c) v,q.reserve,show ‖c‖ = 1/2 from norm_midpoint]
  obtain ⟨z,hz,he,_,h₁,h₂⟩ := DeckTransit.realize p hn hc q.budget q.deficit q.room hd hb
  obtain ⟨hw',hf⟩ := at_right q h₁ h₂
  refine ⟨_,⟨hw',?_⟩,?_⟩
  · simp only [mem_ofPred_eq,sub_re,add_re,natCast_re]
    linarith [q.large,Complex.re_le_norm t, Nat.cast_nonneg (α := ℝ) m,
      show 0 < cutoff by norm_num [cutoff]]
  rw [read_back p hn hv d hz hw' hf (sub_add_cancel _ _),projected,comp_apply,he,
    show W c+a⁻¹-(W c-v)=a⁻¹+v by ring]

theorem cover (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (q : Space a t B R r N m)
    (hl : 3*r < -v.re) (hr : ‖v‖ < 50*r) :
    tau a (fixedPt h a) (a⁻¹+v) ∈ U '' innerBand B := by
  exact image_mono inter_subset_left (cover_bound p hn hv d q hl hr)

end LeanLibrary.CompactReentry
