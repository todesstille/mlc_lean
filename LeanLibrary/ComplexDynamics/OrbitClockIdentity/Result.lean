module

public import LeanLibrary.ComplexDynamics.OrbitClockIdentity.Lift

/-! OrbitClockIdentity — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitClockIdentity

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

theorem calibrated (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) :
    let c := plane n ∘ phase e k
    let y := finalPoint n m M C δ Y G e k
    ∃ i j : ℕ, ∀ s ∈ disc D,
      (quadraticMap (c s))^[i] (c s) = (quadraticMap (c s))^[j] (y s) ∧
      2^i * parameterHeight (c s) = 2^j * potential (c s) (y s) := by
  intro c y
  obtain ⟨hc,hy,h⟩ := aligned g b he hk
  have hd : (interior (disc D)).Nonempty := by
    rw [disc,interior_closedBall _ (show D/4 ≠ 0 by linarith [b.large])]
    exact ⟨_,mem_ball_self (by linarith [b.large])⟩
  obtain ⟨i,j,hij⟩ := same_times (convex_closedBall _ _).isPreconnected hd hc hc hy
    (fun s hs => (h s hs).2.2)
  refine ⟨i,j,?_⟩
  intro s hs
  have hh : (quadraticMap (c s))^[i] (c s) = (quadraticMap (c s))^[j] (y s) := hij s hs
  exact ⟨hh,by rw [parameterHeight,← quadratic_height,← quadratic_height,hh]⟩

/-- This equality includes zero heights and uses one actual terminal
point throughout. In particular there is no additive error per turn. -/
theorem proportion (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    {s w : ℂ} (hs : s ∈ disc D) (hw : w ∈ disc D) :
    let c := plane n ∘ phase e k
    let y := finalPoint n m M C δ Y G e k
    parameterHeight (c s) * potential (c w) (y w) =
      parameterHeight (c w) * potential (c s) (y s) := by
  intro c y
  obtain ⟨i,j,hij⟩ := calibrated g b he hk
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^i ≠ 0)
  rw [← mul_assoc,← mul_assoc,(hij s hs).2,(hij w hw).2]
  ring

end LeanLibrary.OrbitClockIdentity
