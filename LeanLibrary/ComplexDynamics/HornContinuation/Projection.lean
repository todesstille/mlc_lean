module

public import LeanLibrary.ComplexDynamics.HornContinuation.Obstruction

/-! HornContinuation — Projection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornContinuation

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

theorem basin_invariant (w : ℂ) : Q w ∈ basin ↔ w ∈ basin := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by simpa only [recPos,centered,iterate_succ_apply] using hk⟩
  · intro h
    exact incoming_iff.mp ⟨_,shifted (represents h)⟩

theorem region_step (t : ℂ) : t+1 ∈ region ↔ t ∈ region := by
  simp only [region,mem_preimage,trace_step,at_cusp,basin_invariant]

theorem period (t : ℂ) (n : ℕ) :
    (t+n ∈ region ↔ t ∈ region) ∧ (t ∈ region → horn (t+n) = horn t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← add_assoc,region_step]
    exact ⟨ih.1,fun ht => by rw [HornNormalization.shift (ih.1.mpr ht),ih.2 ht]⟩

theorem deck {s : ℂ} (ht : t ∈ region) (hs : turn s = turn t) :
    s ∈ region ∧ horn s - s = horn t - t := by
  have he : turn (s-t) = 1 := by
    rw [turn,mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact hs
  obtain ⟨n,hn⟩ := turn_one_iff.mp he
  rcases n with n|n
  · rw [show s = t + n by linear_combination hn]
    exact ⟨(period t n).1.mpr ht, by rw [(period t n).2 ht]; ring⟩
  · have hh : s + (↑(n+1 : ℕ):ℂ) = t := by
      simp only [Int.cast_negSucc] at hn
      push_cast at hn ⊢
      linear_combination hn
    have hu := (period s (n+1)).1.mp (hh.symm ▸ ht)
    refine ⟨hu, ?_⟩
    rw [← hh,(period s (n+1)).2 hu]; ring

def sheet (z : ℂ) := log z / kappa

theorem projects (hz : z ≠ 0) : turn (sheet z) = z := by
  rw [sheet,turn,mul_div_cancel₀ _ kappa_size.2.2,Complex.exp_log hz]

/-- The nonzero part of the renormalized dynamics, filled at zero. -/
def renorm (z : ℂ) := if z = 0 then 0 else turn (horn (sheet z))

theorem renorm_zero : renorm 0 = 0 := ite_eq_left rfl

theorem semiconjugacy (ht : t ∈ region) : renorm (turn t) = turn (horn t) := by
  have hn : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [renorm,ite_eq_right hn]
  have hi := projects hn
  have he := (deck ht hi).2
  rw [show horn (sheet (turn t)) = horn t + sheet (turn t) - t by linear_combination he]
  unfold turn
  rw [mul_sub,mul_add,Complex.exp_sub,Complex.exp_add]
  change turn (horn t) * turn (sheet (turn t)) / turn t = turn (horn t)
  rw [hi,mul_div_cancel_right₀ _ hn]

end LeanLibrary.HornContinuation
