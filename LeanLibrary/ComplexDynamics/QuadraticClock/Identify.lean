module

public import LeanLibrary.ComplexDynamics.QuadraticClock.Increment
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! QuadraticClock — Identify. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

variable (h : Parametrization Qzero Z)
include h

theorem limit_gap (hz : z ∈ target) :
    Tendsto (gap (start Z z)) atTop (𝓝 z) := by
  have hs : Tendsto (fun n : ℕ => dslope (timer Z) (1+n) (z+n)) atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using (compare_slope h z).add (unit_slope h)
  have he := (hs.mul_const (z-1)).add critical_increment
  rw [one_mul,sub_add_cancel] at he
  apply he.congr
  intro n
  rw [← show z+(n:ℂ)-(1+(n:ℂ)) = z-1 by abel,
    LeanLibrary.MovingMark.dslope_identity,timer_nat h,timer_iterate h hz,gap]
  abel

theorem inside (hz : z ∈ target) : start Z z ∈ basin := by
  have ht := (continuous_re.continuousAt.tendsto.comp (limit_gap h hz)).eventually (lt_mem_nhds (show (0:ℝ) < z.re by
    change 1 ≤ z.re at hz;linarith))
  obtain ⟨n,hn⟩ := ht.exists
  change 0 < (gap (start Z z) n).re at hn
  rw [gap,sub_re] at hn
  exact ⟨n,by linarith [standard n,Nat.cast_nonneg (α := ℝ) n]⟩

/-- The two incoming coordinates agree exactly throughout the whole
closed half-plane, including the critical value and both vertical tails. -/
theorem identifies (hz : z ∈ target) :
    start Z z ∈ basin ∧ coord (start Z z) = z ∧ mark (start Z z) = turn z := by
  have hb := inside h hz
  have he := tendsto_nhds_unique (LeanLibrary.IncomingCompactness.converges hb) (limit_gap h hz)
  exact ⟨hb,he,by rw [mark,he]⟩

end LeanLibrary.QuadraticClock
