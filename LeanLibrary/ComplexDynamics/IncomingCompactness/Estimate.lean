module

public import LeanLibrary.ComplexDynamics.SuccessiveCharts.Result

/-! Compact containment along a connected set of bounded incoming Fatou coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingCompactness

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

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

theorem converges (hw : w ∈ basin) : Tendsto (Δ w) atTop (𝓝 (coord w)) := by
  obtain ⟨s,hs⟩ := exists_gap hw
  have hh := hs.mul ((hs.mul (tends_zero hw)).const_add 1)
  rw [mul_zero,add_zero,mul_one] at hh
  have hd : incoming w s := hh.congr' ((reaches hw).mono fun _ he => (gap_identity he).symm)
  rw [coord_eq hd]
  exact hs

theorem one_step {m : ℝ} (hm : 0 ≤ m)
    (hw : m+4 ≤ (recPos w k).re) (hz : m+4 ≤ (recPos 0 k).re) :
    (1/2+1/(m+3))*‖Δ w k‖ ≤ (1/2+1/(m+2))*‖Δ w (k+1)‖ := by
  have ha : m+3 ≤ ‖recPos w k-1‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re,one_re]; linarith
  have hb : m+3 ≤ ‖recPos 0 k-1‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re,one_re]; linarith
  have hn := norm_pos_iff.mp ((by linarith : 0 < m+3).trans_le ha)
  have hn' := norm_pos_iff.mp ((by linarith : 0 < m+3).trans_le hb)
  have hd : (m+3)^2 ≤ ‖recPos w k-1‖ * ‖recPos 0 k-1‖ := by
    rw [sq]
    exact mul_le_mul ha hb (by linarith) (norm_nonneg _)
  have he : Δ w k - Δ w (k+1) = Δ w k / ((recPos w k-1)*(recPos 0 k-1)) := by
    rw [IncomingBasin.gap,IncomingBasin.gap,
      (IncomingBasin.step (by linarith : 1 < (recPos w k).re)).1,
      (IncomingBasin.step (by linarith : 1 < (recPos 0 k).re)).1]
    field_simp
    ring
  have hh := norm_sub_norm_le (Δ w k) (Δ w (k+1))
  rw [he,norm_div,norm_mul] at hh
  refine (mul_le_mul_of_nonneg_right (attenuation hm hd).2 (norm_nonneg _)).trans ?_
  rw [mul_assoc,sub_mul,one_mul,one_div (‖recPos w k - 1‖ * ‖recPos 0 k - 1‖),inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem lower (hw : 4 ≤ (recPos w k).re) (hz : 4 ≤ (recPos 0 k).re) (n : ℕ) :
    (1/2+1/((n:ℝ)+2))*‖Δ w k‖ ≤ ‖Δ w (n+k)‖ := by
  induction n with
  | zero =>
    rw [Nat.zero_add,Nat.cast_zero,zero_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,one_mul]
  | succ n ih =>
    have h₁ := march (by linarith : 1 < (recPos w k).re) n
    have h₂ := march (by linarith : 1 < (recPos 0 k).re) n
    have hh := one_step (w := w) (k := n+k) (Nat.cast_nonneg (α := ℝ) n)
      (by linarith) (by linarith)
    rw [Nat.cast_succ,show (n:ℝ)+1+2 = (n:ℝ)+3 by ring,Nat.succ_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/2+1/((n:ℝ)+2))
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hh

theorem control (hw : 4 ≤ (recPos w k).re) (hz : 4 ≤ (recPos 0 k).re) :
    ‖Δ w k‖ ≤ 2*‖coord w‖ := by
  have hb : w ∈ basin := ⟨k,by linarith⟩
  have he : (1/2)*‖Δ w k‖ ≤ ‖coord w‖ := by
    apply ge_of_tendsto ((converges hb).comp (tendsto_add_atTop_nat k)).norm
    exact Eventually.of_forall fun i => le_trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
      (lower hw hz i)
  linarith

end LeanLibrary.IncomingCompactness
