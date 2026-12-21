module

public import LeanLibrary.ComplexDynamics.FullTurnLift.Result

/-! The actual terminal return and the two physical readings. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalFlightMarks

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

open LeanLibrary.FullTurnLift

open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {b h : ℝ} {M N : ℕ}

theorem shifted (d₀ : Data n l C δ Y G) (hz : z ∈ gate n C δ u)
    (hr : z.re+m < n-C) :
    printMark n m C δ Y u (row n Y u z) = turn z := by
  have hh : z+m ∈ gate n C δ u := by
    refine ⟨hz.1,?_,?_⟩ <;> rw [add_re,natCast_re] <;> linarith [hz.2.1]
  have hb := (d₀.width_bound hz.1).1
  have he : row n Y u (z+m) = advance n m u (row n Y u z) := by
    exact (walk (d₀.panel hz.1)
      (show z ∈ OrbitComparison.band (width n C u+1) from
        ⟨hz.2.1.le,by linarith [hz.2.2]⟩) (n := m) (by linarith)).symm
  rw [printMark,d₀.value hh he,add_sub_cancel_right]

theorem printed (d₀ : Data n l C δ Y G) (hz : z ∈ gate n C δ u)
    (he : row n Y u z = advance n m u x) : printMark n m C δ Y u x = turn z := by
  rw [printMark,d₀.value hz he,← turn_shift (z-m) m,sub_add_cancel]

/-- At the two heights the same reading delay conjugates the actual
q-th iterate to one application of the horn. -/
theorem match_end (d₀ : Data n l C δ Y G) (hC : 0 < C)
    (hx : ready n l m C δ Y u x) (hy : ready n l m C δ Y u y)
    (he : (quadraticMap (plane n u))^[n+1] x = y)
    (hr : printMark n m C δ Y u x ∈ ball (0:ℂ) (3/2))
    (ha : 2*C+(clock n m C δ Y u x).re+m+(l+3:ℕ)+6 ≤ n)
    (hb : C+(clock n m C δ Y u y).re+m+(l+3:ℕ) < n) :
    horn G u (printMark n m C δ Y u x) = printMark n m C δ Y u y := by
  obtain ⟨z,hz,_,he₁⟩ := hx
  obtain ⟨w,hw,_,he₂⟩ := hy
  rw [d₀.value hz he₁,sub_re,natCast_re] at ha
  rw [d₀.value hw he₂,sub_re,natCast_re] at hb
  rw [printed d₀ hz he₁] at hr ⊢
  rw [printed d₀ hw he₂,HornLimit.forward d₀ hz.1 hC (le_refl (l+3)) (M := z.re)
    (by linarith) hz.2.1 le_rfl hr]
  have hi : (quadraticMap (plane n u))^[n+1] (row n Y u z) = row n Y u w := by
    rw [he₁,he₂,advance,advance,← he,← iterate_add_apply,← iterate_add_apply,
      Nat.add_comm (n+1)]
  rw [hi,shifted d₀ hw (by linarith)]

end LeanLibrary.PhysicalFlightMarks
