module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Selection

/-! InletRayBranch — Branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayBranch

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

open LeanLibrary.MovingPhase

structure Lift (n m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (v e : ℂ) (k : ℕ)
    (K D h : ℝ) (W : ℂ → ℝ → ℂ) : Prop where
  analytic : ∀ t ∈ interval n h, AnalyticOnNhd ℂ (fun s => W s t) (interior (slab K D))
  continuous : ∀ s ∈ slab K D, ContinuousOn (W s) (interval n h)
  member : ∀ s ∈ slab K D, ∀ t ∈ interval n h, W s t ∈ inlet K D
  solves : ∀ s ∈ slab K D, ∀ t ∈ interval n h,
    mapTime G e k s (W s t) = target n m C δ Y G v e k s t
  unique : ∀ s ∈ slab K D, ∀ t ∈ interval n h, ∀ w ∈ inlet K D,
    mapTime G e k s w = target n m C δ Y G v e k s t → w = W s t

theorem lift_interval (g : Frame n l m M C δ Y G v h ρ (64*K) D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hl : late B D k)
    (hd : 9*loss K+2 ≤ D/(8*K)/8) :
    ∃ W, Lift n m C δ Y G v e k K D h W := by
  have hg := relax (by linarith [b.large]) g
  let F := fun t s => branch n m C δ Y G v e k s t
  have hc : ∀ t ∈ interval n h, ∃ f, Selection (F t) (fun _ => (D:ℂ)) (slab K D) (D/(8*K)) f :=
    fun t ht => select (fun _ hs => small g b he hk hl hd hs ht)
  choose! f hf using hc
  have hD : 0 < D := by linarith [b.large]
  have hK : 0 < K := by linarith [b.level.toBounds.unit]
  have hi : closedBall (D:ℂ) (D/(8*K)) ⊆ inlet K D := by
    apply closedBall_subset_closedBall
    gcongr;linarith
  have hm (s) (hs : s ∈ slab K D) (t) (ht : t ∈ interval n h) :=
    hi ((hf t ht).mem hs)
  have heq (s) (hs : s ∈ slab K D) (t) (ht : t ∈ interval n h) :
      mapTime G e k s (f t s) = target n m C δ Y G v e k s t := by
    have hh := (hf t ht).equation s hs
    unfold F branch at hh
    linear_combination -hh
  refine ⟨fun s t => f t s,?_,?_,hm,heq,?_⟩
  · intro t ht
    apply analytic_solution (hf t ht)
    intro s hs U hu hw
    have ha := (reserve b hs).1
    exact (hu.sub (composed hg b he hk ha hu (hi hw))).add
      ((regular_target hg b he hk ha).1 t ht)
  · intro s hs
    have ha := (reserve b hs).1
    obtain ⟨φ,hφ⟩ := InletReversal.solve hg b he hk ha hl hd
    apply (hφ.continuous.comp (regular_target hg b he hk ha).2
      (fun t ht => aims g b he hk hs ht)).congr
    intro t ht
    have hb := hm s hs t ht
    exact (hφ.unique _ (aims g b he hk hs ht) _ (by
      rw [show 2*(D/(8*K)) = D/(4*K) by ring];exact hb) (heq s hs t ht))
  intro s hs t ht w hw hw'
  refine (hf t ht).unique s hs w ?_ ?_
  · rw [show 2*(D/(8*K)) = D/(4*K) by ring];exact hw
  unfold F branch
  rw [hw',sub_add_cancel]

end LeanLibrary.InletRayBranch
