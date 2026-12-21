module

public import LeanLibrary.ComplexDynamics.WindowProducts.Result
public import LeanLibrary.ComplexDynamics.GreenTransport.Result
public import TauCeti.Analysis.Green.Directional

/-! Affine fibers and exact change of area for the two trapezoids of the model cell. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidIntegral

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.GreenTransport
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

/-- The lower angular graph is d*x+l and the upper graph is its
reflection about 1/2. For the tip use d = -1, l = 1/2. -/
def low (d l x : ℝ) := d*x+l
def high (d l x : ℝ) := 1-low d l x
def width (d l x : ℝ) := high d l x-low d l x
def trapezoid (d l a b : ℝ) := verticalRegion a b (low d l) (high d l)
def box (a b : ℝ) := verticalRegion a b (fun _ => 0) (fun _ => 1)
def line (d l x y : ℝ) : ℂ := ⟨x,low d l x+width d l x*y⟩
def frame (d l : ℝ) (z : ℂ) := line d l z.re z.im
def bottom (d l x : ℝ) : ℂ := ⟨x,low d l x⟩
def top (d l x : ℝ) : ℂ := ⟨x,high d l x⟩
def Valid (d l a b : ℝ) := a ≤ b ∧ ∀ x ∈ Icc a b, low d l x ≤ high d l x

theorem low_cont (d l : ℝ) : Continuous (low d l) := by unfold low;fun_prop
theorem high_cont (d l : ℝ) : Continuous (high d l) := continuous_const.sub (low_cont ..)
theorem width_cont (d l : ℝ) : Continuous (width d l) := (high_cont ..).sub (low_cont ..)

theorem compact (d l a b : ℝ) : IsCompact (trapezoid d l a b) :=
  isCompact_verticalRegion (low_cont ..).continuousOn (high_cont ..).continuousOn
theorem box_compact (a b : ℝ) : IsCompact (box a b) :=
  isCompact_verticalRegion continuousOn_const continuousOn_const

theorem horizontal (a b : ℝ) :
    box a b = horizontalRegion 0 1 (fun _ => a) (fun _ => b) := by
  ext w
  rw [box,mem_verticalRegion,mem_horizontalRegion,and_comm]

theorem left (d l x : ℝ) : line d l x 0 = bottom d l x := by simp [line,bottom]
theorem right (d l x : ℝ) : line d l x 1 = top d l x := by simp [line,top,width]

theorem box_mem : z ∈ box a b ↔ z.re ∈ Icc a b ∧ z.im ∈ Icc (0:ℝ) 1 :=
  mem_verticalRegion

theorem mem : z ∈ trapezoid d l a b ↔
    z.re ∈ Icc a b ∧ z.im ∈ Icc (low d l z.re) (high d l z.re) :=
  mem_verticalRegion

theorem maps (h : Valid d l a b) : MapsTo (frame d l) (box a b) (trapezoid d l a b) := by
  intro w hw
  rw [box_mem] at hw
  rw [mem]
  have hh : 0 ≤ width d l w.re := sub_nonneg.mpr (h.2 _ hw.1)
  have he : w.im ∈ Icc (0:ℝ) 1 := hw.2
  exact ⟨hw.1,le_add_of_nonneg_right (mul_nonneg hh he.1),by
    change low d l w.re+width d l w.re*w.im ≤ high d l w.re
    exact (add_le_add_right (mul_le_of_le_one_right hh he.2) _).trans_eq
      (by unfold width;ring)⟩

theorem frame_cont (d l : ℝ) : Continuous (frame d l) := by
  change Continuous (fun z : ℂ => Complex.mk z.re (low d l z.re+width d l z.re*z.im))
  simp only [Complex.mk_eq_add_mul_I]
  unfold width high low
  fun_prop

end LeanLibrary.TrapezoidIntegral
