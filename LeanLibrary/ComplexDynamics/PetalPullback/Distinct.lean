module

public import LeanLibrary.ComplexDynamics.PetalPullback.Defs

public section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

theorem chart_separation {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n)
    (hn : 0 < n) {w : ℂ} (hw : w ∈ halfDomain C.R) :
    C.ι (C.F w) ≠ C.ι w := by
  -- BEGIN PROOF
  have hw' : 0 < w.re := C.radius.trans hw
  have hu : u ≠ 0 := by
    intro he
    apply C.regular w hw'
    simp [C.formula, he]
  intro he
  have hf : IsFixedPt ((quadraticMap c)^[n]) (C.ι w) := (C.semi w hw).symm.trans he
  have hl := chart_converges C (C.ι w) ⟨w, hw, rfl⟩
  have hseq : (fun k : ℕ => (quadraticMap c)^[n * k] (C.ι w)) = fun _ => C.ι w := by
    funext k
    rw [Function.iterate_mul]
    exact (hf.iterate k).eq
  rw [hseq] at hl
  have ha : C.ι w = a := tendsto_nhds_unique tendsto_const_nhds hl
  have hz : u * Complex.exp (-(Complex.log w / (ν : ℂ))) = 0 := by
    have hh : a + u * Complex.exp (-(Complex.log w / (ν : ℂ))) = a + 0 := by
      simpa only [C.formula, add_zero] using ha
    exact add_left_cancel hh
  exact mul_ne_zero hu (Complex.exp_ne_zero _) hz
  -- END PROOF

end LeanLibrary.PetalPullback
