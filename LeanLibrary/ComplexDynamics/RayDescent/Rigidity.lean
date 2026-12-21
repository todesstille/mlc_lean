module

public import LeanLibrary.ComplexDynamics.RayDescent.Ratio

/-! RayDescent — Rigidity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

/-- Continuous lifts on a connected set cannot switch between sheets,
even with no common bound on the time needed to see the same orbit. -/
theorem rigidity (hs : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hh : ∀ t ∈ S, g t ∈ aboveCritical c) (he : ∀ t ∈ S, meet c (f t) (g t))
    (hx : x ∈ S) (ha : f x = g x) : EqOn f g S := by
  have hk (t) (ht : t ∈ S) : f t ∈ aboveCritical c := by
    change potential c 0 < potential c (f t)
    rw [height_eq (he t ht)]
    exact hh t ht
  let A (t : E) := highInput c (f t) / highInput c (g t)
  have hc : ContinuousOn A S := by
    intro t ht
    exact (((input_regular (hk t ht)).1.continuousAt).comp_continuousWithinAt (hf t ht)).div
      (((input_regular (hh t ht)).1.continuousAt).comp_continuousWithinAt (hg t ht))
      (input_data (hh t ht)).1.2
  have h0 : A x = 1 := by unfold A;rw [ha,div_self (input_data (hh x hx)).1.2]
  have hi := (countable.image (fun v => ‖v-1‖)).dense_compl ℝ
  intro t ht
  have h1 : A t = 1 := by
    by_contra hn
    obtain ⟨d,hd,hb⟩ := hi.exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    obtain ⟨s,hz,hez⟩ := hs.intermediate_value hx ht (hc.sub continuousOn_const).norm
      (show d ∈ Icc ‖A x - 1‖ ‖A t - 1‖ from ⟨by simpa [h0] using hb.1.le,hb.2.le⟩)
    exact hd ⟨A s,phase_ratio (hk s hz) (hh s hz) (he s hz),hez⟩
  have h2 := (div_eq_one_iff_eq (input_data (hh t ht)).1.2).mp h1
  exact (input_data (hk t ht)).2.symm.trans
    ((congrArg (highPoint c (basinSeries c)) h2).trans (input_data (hh t ht)).2)

end LeanLibrary.RayDescent
