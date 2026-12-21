module

public import LeanLibrary.ComplexDynamics.InletParentRay.Margin

/-! InletParentRay — Hit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletParentRay

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

/-- A parameter-ray solution is a point of the same inverse equation. -/
theorem critical_hit (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hc : Clocked n m M C δ Y G D R e k i) (hi : i+η = j*(n+1))
    (hs : s ∈ disc D) (ht : t ∈ interval n h)
    (ha : parameterRay (squareIter η v) (t / 2^i) = plane n (phase e k s)) :
    let a := phase e k s
    let x := input n m M C δ Y a
    mapTime G e k s (readout G a x) = InletRayBranch.target n m C δ Y G v e k s t := by
  intro a x
  have hp := g.ht.trans_le ht.1
  have hu := (iterated_direction g.angle η).1
  have hh := critical_on_ray hu (show 0 < t/2^i by positivity)
  rw [ha] at hh
  have hv := upper_iterate hu hh.1 i
  rw [hh.2,← power_add,hi,loop g.angle,mul_div_cancel₀ _ (by positivity)] at hv
  obtain ⟨d,hd,hd'⟩ := hc
  have hg : (horn G a)^[k] x = output n m C δ Y v a t := by
    refine SatelliteReadback.recover g b he hk hs hd ?_
    have heq := hd' s hs
    dsimp only at heq
    rw [add_comm i m,iterate_add_apply,hv] at heq
    exact heq.symm
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have heq : launch G (detune e k s) (readout G a x) = x := by
    change transit (base G _) (transit (base G (detune e k s)) (criticalValue*x)) /
      criticalValue = x
    rw [transit_involution hf,mul_div_cancel_left₀ _ cv_ne]
  have hid : endpointMark G e k s (readout G a x) = output n m C δ Y v a t := by
    rw [endpointMark,InletOrbitClock.physical,mul_div_cancel_left₀ _ cv_ne,heq]
    exact hg
  rw [mapTime,hid];rfl

theorem shrink (hd : 0 ≤ D) (g : Frame n l m M C δ Y G v h ρ (1024*K) D R) :
    Frame n l m M C δ Y G v h ρ (64*K) D R := by
  refine ⟨g.data,g.positive,g.pos,g.fits,g.room,g.norm,g.angle,g.ht,g.free,?_,?_⟩
  · intro u hu
    obtain ⟨hx,hh,ht⟩ := g.x _ hu
    exact ⟨hx,hh,by linarith⟩
  intro u hu t ht
  obtain ⟨hx,hh,hm,hb⟩ := g.y _ hu _ ht
  exact ⟨hx,hh,hm,by linarith⟩

theorem interior_hit (g : Frame n l m M C δ Y G v h ρ (1024*K) D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hc : Clocked n m M C δ Y G D R e k i) (hi : i+η = j*(n+1))
    (hs : s ∈ disc D) (ht : t ∈ interval n h)
    (ha : parameterRay (squareIter η v) (t / 2^i) = plane n (phase e k s))
    (hl : late B D k) (hd : 9*loss K+2 ≤ D/(1024*K))
    (hw : Lift n m C δ Y G v e k K D h W₀) :
    s ∈ interior (slab K D) ∧
      W₀ s t = readout G (phase e k s) (input n m M C δ Y (phase e k s)) := by
  have hp : 0 < K := by linarith [b.level.toBounds.unit]
  have hD : 0 < D := by linarith [b.large]
  have h₀ := relax hD.le (shrink hD.le g)
  have hu : phase e k s ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  let x := readout G (phase e k s) (input n m M C δ Y (phase e k s))
  let y := InletRayBranch.target n m C δ Y G v e k s t
  have hx : x ∈ inlet K D := by
    rw [inlet,mem_closedBall,dist_eq_norm,le_div_iff₀ (by positivity),mul_comm]
    exact (h₀.x _ hu).2.2
  have hh : mapTime G e k s x = y := critical_hit h₀ b he hk hc hi hs ht ha
  have h₁ : ‖x-D‖ ≤ D/(4096*K) := by
    rw [le_div_iff₀ (by positivity),mul_comm,show 4096*K=4*(1024*K) by ring]
    exact (g.x _ hu).2.2
  have h₂ : ‖y+D‖ ≤ D/(4096*K) := by
    rw [le_div_iff₀ (by positivity),mul_comm,show 4096*K=4*(1024*K) by ring]
    exact (g.y _ hu _ ht).2.2.2
  have h₃ := translation h₀ b he hk hs hx hl
  rw [hh] at h₃
  have hz : s ∈ interior (slab K D) := by
    rw [slab,interior_closedBall _ (by positivity),mem_ball,dist_eq_norm,neg_mul,sub_neg_eq_add]
    rw [show s+2*D = (y+D-(x-D))-(y-(x+s)) by ring]
    refine ((norm_sub_le_of_le (norm_sub_le_of_le h₂ h₁) h₃)).trans_lt ?_
    linarith [show D/(1024*K) = 4*(D/(4096*K)) by ring,
      show D/(256*K) = 16*(D/(4096*K)) by ring,show 0 < D/(4096*K) by positivity]
  exact ⟨hz,(hw.unique _ (interior_subset hz) _ ht x hx hh).symm⟩

end LeanLibrary.InletParentRay
