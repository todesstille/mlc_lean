module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Forward

/-! ForwardSatelliteTime — Common. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardSatelliteTime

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

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

theorem terminal (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hM : 0 < M) (hs : s ∈ disc D) :
    let a := phase e k s
    ∃ i : ℕ, (quadraticMap (plane n a))^[i] (plane n a) = finalPoint n m M C δ Y G e k s := by
  intro a
  obtain ⟨hl,hr,hc⟩ := (sheet_on_disc (g.ports.markings g.data g.fits) b he hk).2 s hs
  have ha : a ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hu := ball_subset_ball g.fits ha
  have hw := (g.data.width_bound hu).1
  have hm : 2+(l:ℝ) ≤ width n C a+1 :=
    by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨w,hw₁,hw₂,hh,i,hi⟩ := through g.data hu hm (g.data.read (g.x _ ha).1)
    (b.pos.trans_le hk) (fun j hj => (hc.1 j hj.le).2)
  have heq : w = mark n m M C δ Y G e k s := unique hw₁ hw₂ hl hr (hh.symm.trans hc.2)
  have hj : 0 < i + M*(n+1) := by positivity
  refine ⟨i + M*(n+1) - 1,?_⟩
  have hf : quadraticMap (plane n a) 0 = plane n a := by simp [quadraticMap]
  change _ = row n Y a (mark n m M C δ Y G e k s)
  rw [← heq,← hi,PhysicalFlightMarks.initial,RootPetal.advance,← iterate_add_apply]
  conv => rhs; rw [← Nat.sub_add_cancel hj,iterate_add_apply,iterate_one,hf]

/-- Every parameter on the disc has a genuine forward landing on
the same analytic endpoint. No extra iterates of the endpoint occur. -/
theorem time_exists (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hM : 0 < M) :
    ∃ i : ℕ, ∀ s ∈ disc D,
      let c := plane n (phase e k s)
      (quadraticMap c)^[i] c = finalPoint n m M C δ Y G e k s := by
  obtain ⟨hc,hy,_⟩ := aligned g b he hk
  have hd : (interior (disc D)).Nonempty := by
    rw [disc,interior_closedBall _ (show D/4 ≠ 0 by linarith [b.large])]
    exact ⟨_,mem_ball_self (by linarith [b.large])⟩
  obtain ⟨i,_,hi⟩ := rigidity (convex_closedBall _ _).isPreconnected hd
    (orbit_analytic hc hc) (fun _ => hy) (fun s hs => by
      obtain ⟨j,hj⟩ := terminal g b he hk hM hs
      exact ⟨j,0,hj⟩)
  exact ⟨i,fun _ hs => hi hs⟩

end LeanLibrary.ForwardSatelliteTime
