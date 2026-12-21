module

public import LeanLibrary.ComplexDynamics.InletParentRay.Early

/-! InletParentRay — Access. -/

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

theorem enough (g : Frame n l m M C δ Y G v h ρ K D R)
    {d : ℕ} (h₁ : d ≤ n+1) (hk : 8 ≤ k) (hη : η ≤ 1) (hi : i+η = (M+k)*(n+1))
    (hr : |(r':ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4) :
    (k-8)*(n+1) ≤ i ∧ m+(k-8)*(n+1)+d ≤ r' := by
  have ha : k*(n+1) ≤ r'+(n+1) := by
    exact_mod_cast (show (↑(k*(n+1)):ℝ) ≤ r'+(n+1:ℝ) by
      linarith [(abs_le.mp hr).1,g.room,g.positive,Nat.cast_nonneg (α := ℝ) l])
  have hb : m ≤ n+1 := by
    exact_mod_cast (show (m:ℝ) ≤ n+1 by
      linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) l])
  have ht : k*(n+1) = (k-8)*(n+1)+8*(n+1) := by rw [← Nat.add_mul,Nat.sub_add_cancel hk]
  rw [Nat.add_mul] at hi
  omega

theorem clear (g : Frame n l m M C δ Y G v (startHeight n M) ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hc : Clocked n m M C δ Y G D R e k i) (hi : i+η = (M+k)*(n+1))
    (hη : η ≤ 1) (h₈ : 8 ≤ k)
    (hb : ∀ a ∈ ball (-1:ℂ) δ, ∀ b : ℂ, 1 < b.re → b.re < 2 →
      potential (plane n a) (row n Y a b) ≤ 2^(n+1))
    (hs : s ∈ disc D) (ht : startHeight n M ≤ t) :
    potential (plane n (phase e k s)) 0 < t / 2^((k-8)*(n+1)) := by
  obtain ⟨j,hj,hf⟩ := hc
  have hu : phase e k s ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hd : j ≤ n+1 := by
    exact_mod_cast (show (j:ℝ) ≤ n+1 by
      linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) l])
  obtain ⟨hl,hr,_⟩ := (aligned g b he hk).2.2 s hs
  exact margin ht hi hη h₈ hd (hf s hs) (hb _ (ball_subset_ball g.fits hu) _ hl hr)

/-- A full pullback with one well-placed parameter ray selects the
periodic parent, throughout an open phase disk. -/
theorem parent (g : Frame n l m M C δ Y G v h ρ (1024*K) D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hc : Clocked n m M C δ Y G D R e k i) (hi : i+η = (M+k)*(n+1))
    (hη : η ≤ 1) (h₈ : 8 ≤ k)
    (hs : s ∈ disc D) (ht : t ∈ interval n h)
    (ha : parameterRay (squareIter η v) (t / 2^i) = plane n (phase e k s))
    (hl : late B D k) (hd : 9*loss K+2 ≤ D/(1024*K))
    (hw : Lift n m C δ Y G v e k K D h W₀)
    (hR : |(r':ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4) (hr : Transports n D Y G e k r' K)
    (hH : ∀ s ∈ interior (slab K D),
      potential (plane n (phase e k s)) 0 < t / 2^((k-8)*(n+1))) :
    ∃ H : ℕ, ∀ z ∈ interior (slab K D),
      let c := plane n (phase e k z)
      (quadraticMap c)^[H] (inletPoint n Y G (detune e k z) (W₀ z t)) =
        upperRay c v (t / 2^((k-8)*(n+1))) := by
  have hD : 0 < D := by linarith [b.large]
  have gg := shrink hD.le g
  have g₀ := relax hD.le gg
  obtain ⟨hs',hh⟩ := interior_hit g b he hk hc hi hs ht ha hl hd hw
  obtain ⟨d,h₁,hf⟩ := early g₀ b he hk hs (hw.member _ (interior_subset hs') _ ht) hh
  have hm : interior (slab K D) ⊆ disc D := fun _ hz => (reserve b (interior_subset hz)).1
  have hx : AnalyticOnNhd ℂ (fun z => inletPoint n Y G (detune e k z) (W₀ z t))
      (interior (slab K D)) := by
    intro z hz
    exact (regular_pair g₀ b he hk (FlightSelection.regular hD (hm hz) k e) rfl
      (hw.analytic t ht z hz) (hm hz) (hw.member _ (interior_subset hz) _ ht)).1
  have hp : IsPreconnected (interior (slab K D)) :=
    (convex_closedBall _ _).interior.isPreconnected
  have ho : (interior (interior (slab K D))).Nonempty := by
    rw [interior_interior];exact ⟨s,hs'⟩
  obtain ⟨h₂,h₃⟩ := enough g h₁ h₈ hη hi hR
  obtain ⟨H,_,hH'⟩ := InletRayIdentity.locate (g.ht.trans_le ht.1) g.angle hi h₂ hp ho
    ((aligned g₀ b he hk).1.mono hm) hx hH hs' ha hf h₃ (by
      intro z hz
      obtain ⟨j,_,hj⟩ := hw.physical gg b he hk hr (interior_subset hz) ht
      exact ⟨j,hj⟩)
  exact ⟨H,hH'⟩

end LeanLibrary.InletParentRay
