module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Reciprocal

/-! IncomingBasin — Price. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingBasin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

def gap (w : ℂ) (k : ℕ) := recPos w k - recPos 0 k

theorem standard (k : ℕ) : 2 + (k:ℝ) ≤ (recPos 0 k).re := by
  simpa [critical_base] using march (w := 0) (k := 0) (by norm_num [critical_base]) k

theorem gap_step (h : 1 < (recPos w k).re) (hn : 0 < n) :
    ‖gap w (n+k+1)-gap w (n+k)‖ ≤ ‖gap w (n+k)‖ / (n:ℝ)^2 := by
  have ha := march h n
  have hb := standard (n+k)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  push_cast at hb
  have hx : (n:ℝ) ≤ ‖recPos w (n+k)-1‖ := by
    refine le_trans ?_ (re_le_norm _); rw [sub_re,one_re];linarith
  have hy : (n:ℝ) ≤ ‖recPos 0 (n+k)-1‖ := by
    refine le_trans ?_ (re_le_norm _); rw [sub_re,one_re];linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx' := norm_pos_iff.mp (hp.trans_le hx)
  have hy' := norm_pos_iff.mp (hp.trans_le hy)
  have hh : gap w (n+k+1)-gap w (n+k) =
      -gap w (n+k)/((recPos w (n+k)-1)*(recPos 0 (n+k)-1)) := by
    rw [gap,gap,(step (w := w) (k := n+k) (by linarith)).1,
      (step (w := 0) (k := n+k) (by linarith [Nat.cast_nonneg (α := ℝ) k])).1]
    field_simp
    ring
  rw [hh,norm_div,norm_neg,norm_mul,pow_two]
  gcongr

theorem real_price (hn : 4 ≤ (n:ℝ)) :
    1/(n:ℝ)^2 ≤ 2/(n:ℝ) - 2/((n:ℝ)+1) := by
  have hp : (0:ℝ) < n := by linarith
  field_simp
  nlinarith

end LeanLibrary.IncomingBasin
