module

public import LeanLibrary.ComplexDynamics.HighTransit.Operations

/-! A complete flight from the right strip to the next translate of its left end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- Both coordinates belong to the same chart. The target lift is prescribed exactly. -/
structure Bridge (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (W : ℂ → ℂ) (N n : ℕ) (w z : ℂ) : Prop where
  left : w ∈ wide N
  right : z ∈ wide N
  flight : Flight h a D n (extended h a W N z) (extended h a W N w + a⁻¹)

theorem Bridge.unique (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (b : Bridge h a D W N n w z) (c : Bridge h a D W N n w v) : z = v := by
  apply p.wide_unique hn b.right c.right
  rw [projected,comp_apply,comp_apply,b.flight.unique p c.flight]

theorem Bridge.project (p : Passage h a D R ρ W) (b : Bridge h a D W N n w z) :
    (twist h (turn a))^[n] (projected h a W N z) = projected h a W N w := by
  rw [projected,comp_apply,comp_apply,b.flight.project p,CylinderProjection.period
    p.control.input.nonzero]

theorem from_seam (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hw : w ∈ strip) (hr : 8*tolerance+4 ≤ r)
    (hN : a⁻¹.re ≤ N+r) (ht : 10000*r ≤ a⁻¹.re)
    (hm : 4*r ≤ n) (hu : (n:ℝ) ≤ 100*r)
    (hc : 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re) (hh : 12*(D+2*(n:ℝ)+2) ≤ |w.im|) :
    ∃ z ∈ wide N, Flight h a D n (extended h a W N z) (W w+a⁻¹) ∧
      a⁻¹.re-5002*r ≤ z.re ∧ z.re ≤ a⁻¹.re-r ∧ ‖z-(w+a⁻¹)‖ ≤ 130*r := by
  obtain ⟨u,hf,he⟩ := backtrack p n (clear_ball p hw
    (by linarith : 64*(D+(2*(n:ℝ)+2)) ≤ a⁻¹.re) (by linarith) (by positivity))
  let v := W w - u
  have hd : 3*r ≤ v.re := by
    have hl := Complex.re_le_norm (u-(W w-n))
    rw [sub_re,sub_re,natCast_re] at hl
    unfold v;rw [sub_re];linarith
  have hv : ‖v‖ ≤ 125*r := by
    have h := norm_sub_le (n:ℂ) (u-(W w-n))
    rw [show (n:ℂ)-(u-(W w-n)) = v by unfold v;ring,norm_natCast] at h
    linarith
  obtain ⟨z,hz,hz',hb,hl,hr'⟩ := DeckTransit.realize p hn hw hr hN ht hd
    (by linarith [tolerance_pos] : ‖v‖ ≤ 5000*r)
  rw [show W w+a⁻¹-v = u+a⁻¹ by unfold v;ring] at hz'
  refine ⟨z,hz,hz'.symm ▸ (hf.translate p),hl,hr',?_⟩
  have h := norm_sub_le (z-(w+a⁻¹-v)) v
  rw [show z-(w+a⁻¹-v)-v=z-(w+a⁻¹) by ring] at h
  linarith [tolerance_pos]

end LeanLibrary.HighTransit
