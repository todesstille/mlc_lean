module

public import LeanLibrary.ComplexDynamics.ReturningHalfPlane.Sheet

/-! ReturningHalfPlane — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturningHalfPlane

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.RepellingFatou
open LeanLibrary.FlightSelection LeanLibrary.MovingFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.InouShishikuraDomain LeanLibrary.RootPetal
variable {e u : ℂ} {n N : ℕ} {ρ : ℝ} {G : ℂ → ℂ → ℂ} {Y : ℂ → ℝ → ℂ} {X : ℂ → ℂ}

variable {J : Set ℝ} {l r : ℝ}

theorem sheet_on_disc
    (h : Marks K D ρ J l r (base G) (scaled X) Y)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) :
    let W := sheet ∘ lastMark G X e k
    AnalyticOnNhd ℂ W (disc D) ∧ ∀ s ∈ disc D,
      1 < (W s).re ∧ (W s).re < 2 ∧
        crosses G (phaseOf (detune e k s)) (X (phaseOf (detune e k s))) (turn (W s)) k := by
  intro W
  have hd : 0 < D := by linarith [b.large]
  have hv : criticalValue ≠ 0 := by norm_num [criticalValue]
  constructor
  · intro s hs
    have hh := h.orbit (b.offset he hk hs) (k := k)
      (fun i hi => ((h.passage b he hk hs h.lo).1 i hi.le).2)
    have ha := ((hh.comp (regular hd hs k e)).div_const (c := criticalValue))
    have hg : AnalyticAt ℂ (lastMark G X e k) s := by
      apply ha.congr
      filter_upwards with a
      rw [comp_apply,physical_time,mul_div_cancel_left₀ _ hv]
      rfl
    exact (regular_sheet (negative h b he hk hs)).comp hg
  intro s hs
  obtain ⟨hl,hr,hf⟩ := read_sheet (negative h b he hk hs)
  refine ⟨hl,hr,?_,hf.symm⟩
  intro i hi
  have hx := (h.passage b he hk hs h.lo).1 i hi
  rw [physical_time] at hx
  constructor
  · exact right_ne_zero_of_mul hx.1
  have hh := hx.2
  rw [norm_mul,criticalValue,norm_div] at hh
  norm_num [QuantitativeInverse.radius] at hh
  rw [mem_ball_zero_iff]
  linarith

end LeanLibrary.ReturningHalfPlane
