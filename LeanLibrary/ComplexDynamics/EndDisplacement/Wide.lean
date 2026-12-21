module

public import LeanLibrary.ComplexDynamics.EndDisplacement.Finite

/-! Affine differences on the entire projected strip, with a moving chart argument. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndDisplacement

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.EndSlope
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {d V : ℕ → ℂ}

theorem wide_slope (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (e : AtEnd h a d s b) (hv : Tendsto V atTop (𝓝 z)) (hz : z ∈ wide N) :
    Tendsto (fun j => extended h a W N (V j + d j) - W (d j)) atTop (𝓝 (b*z)) ∧
    Tendsto (fun j => projected h a W N (V j + d j)) atTop (𝓝 s) := by
  let k := index N z
  let v (j : ℕ) := V j - (k:ℂ)
  let Y (j : ℕ) := W (v j + d j)
  have ht : Tendsto v atTop (𝓝 (z-k)) := hv.sub_const _
  have hs : z-k ∈ slice := index_in hz
  have hh : ∀ᶠ j in atTop, v j + d j ∈ slice := by
    filter_upwards [ht.eventually (slice_open.eventually_mem hs)] with j hj
    simpa [slice,e.vertical] using hj
  have hy : Tendsto (fun j => tau a (fixedPt h a) (Y j)) atTop (𝓝 s) :=
    e.project p ht (slice_strip hs)
  have hf : ∀ᶠ j in atTop, Flight h a D k (Y j) (extended h a W N (V j + d j)) := by
    filter_upwards [hh] with j hj
    have hu : V j+d j-k = v j + d j := by unfold v;ring
    rw [p.patch (index_le N z) (hu.symm ▸ hj),hu]
    exact path_flight p (slice_strip hj) (limit_index hn (index_le N z))
  constructor
  · have hh' := finite_shift (n := k) p e hy (hf.mono (fun _ h => h.stays))
    have hb := slope e p ht (slice_strip hs)
    rw [show b*z = k*b+b*(z-k) by ring]
    apply (hh'.add hb).congr'
    filter_upwards [hf] with j hj
    rw [hj.end_eq]
    unfold Y v;ring
  · apply (((fixed p.control.input e).iterate k).comp hy).congr'
    filter_upwards [hf] with j hj using hj.project p

end LeanLibrary.EndDisplacement
