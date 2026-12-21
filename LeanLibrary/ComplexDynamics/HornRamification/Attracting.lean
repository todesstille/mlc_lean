module

public import LeanLibrary.ComplexDynamics.HornContinuation.Result

/-! The only possible branch value of the critical horn is the projected critical mark. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornRamification

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

open LeanLibrary.HornNormalization

open LeanLibrary.AbelSeam

open LeanLibrary.HornContinuation

def sep (w z : ℂ) (k : ℕ) := recPos w k - recPos z k

theorem pair_step {m : ℝ} (hm : 0 ≤ m)
    (hw : m+4 ≤ (recPos w k).re) (hz : m+4 ≤ (recPos z k).re) :
    (1/2+1/(m+3))*‖sep w z k‖ ≤ (1/2+1/(m+2))*‖sep w z (k+1)‖ := by
  have ha : m+3 ≤ ‖recPos w k-1‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re,one_re]; linarith
  have hb : m+3 ≤ ‖recPos z k-1‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re,one_re]; linarith
  have hn := norm_pos_iff.mp ((by linarith : 0 < m+3).trans_le ha)
  have hn' := norm_pos_iff.mp ((by linarith : 0 < m+3).trans_le hb)
  have hd : (m+3)^2 ≤ ‖recPos w k-1‖ * ‖recPos z k-1‖ := by
    rw [sq]
    exact mul_le_mul ha hb (by linarith) (norm_nonneg _)
  have he : sep w z k - sep w z (k+1) = sep w z k / ((recPos w k-1)*(recPos z k-1)) := by
    rw [sep,sep,
      (IncomingBasin.step (by linarith : 1 < (recPos w k).re)).1,
      (IncomingBasin.step (by linarith : 1 < (recPos z k).re)).1]
    field_simp
    ring
  have hh := norm_sub_norm_le (sep w z k) (sep w z (k+1))
  rw [he,norm_div,norm_mul] at hh
  refine (mul_le_mul_of_nonneg_right (attenuation hm hd).2 (norm_nonneg _)).trans ?_
  rw [mul_assoc,sub_mul,one_mul,one_div (‖recPos w k - 1‖ * ‖recPos z k - 1‖),inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem separation (hw : 4 ≤ (recPos w k).re) (hz : 4 ≤ (recPos z k).re) (n : ℕ) :
    (1/2+1/((n:ℝ)+2))*‖sep w z k‖ ≤ ‖sep w z (n+k)‖ := by
  induction n with
  | zero =>
    rw [Nat.zero_add,Nat.cast_zero,zero_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,one_mul]
  | succ n ih =>
    have h₁ := march (by linarith : 1 < (recPos w k).re) n
    have h₂ := march (by linarith : 1 < (recPos z k).re) n
    have hh := pair_step (w := w) (k := n+k) (Nat.cast_nonneg (α := ℝ) n)
      (by linarith) (by linarith)
    rw [Nat.cast_succ,show (n:ℝ)+1+2 = (n:ℝ)+3 by ring,Nat.succ_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/2+1/((n:ℝ)+2))
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hh


theorem late_injective : InjOn coord {x : ℂ | 4 < (recPos x 0).re} := by
  intro w hw z hz he
  change 4 < (recPos w 0).re at hw
  change 4 < (recPos z 0).re at hz
  have ha := IncomingCompactness.converges (w := w) ⟨0,by linarith⟩
  have hb := IncomingCompactness.converges (w := z) ⟨0,by linarith⟩
  have ht : Tendsto (sep w z) atTop (𝓝 0) := by
    have hh := ha.sub hb
    rw [he,sub_self] at hh
    refine hh.congr (fun n => ?_)
    simp [IncomingBasin.gap,sep]
  have hu : (1/2)*‖sep w z 0‖ ≤ 0 := by
    have hh := ht.norm
    rw [norm_zero] at hh
    apply ge_of_tendsto hh
    exact Eventually.of_forall fun i => le_trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
      (separation hw.le hz.le i)
  have he' : sep w z 0 = 0 := norm_le_zero_iff.mp (by linarith)
  rw [sep,sub_eq_zero] at he'
  simpa [recPos,centered] using he'

theorem late_derivative (hw : 4 < (recPos w 0).re) : deriv coord w ≠ 0 := by
  have hh : w ∈ basin := ⟨0,by linarith⟩
  have hc : ContinuousAt (fun z => recPos z 0) w :=
    ((IncomingCompactness.continuous_centered 0).continuousAt.inv₀
      (IncomingCompactness.avoids hh 0)).neg
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (LavaursAccess.incoming_analytic _ hh)).mp ⟨_,(continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds hw),late_injective⟩

end LeanLibrary.HornRamification
