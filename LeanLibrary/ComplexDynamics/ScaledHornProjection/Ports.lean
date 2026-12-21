module

public import LeanLibrary.ComplexDynamics.ScaledHornProjection.Scale

/-! ScaledHornProjection — Ports. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ScaledHornProjection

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

/-- Interface on the projected physical marks, in the unshifted
parameter u. The terminal marking is indexed by actual ray heights. -/
structure Ports (K D ρ : ℝ) (J : Set ℝ) (t₀ t₁ : ℝ)
    (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (H : ℂ → ℝ → ℂ) : Prop where
  pos : 0 < ρ
  connected : IsPreconnected J
  lo : t₀ ∈ J
  hi : t₁ ∈ J
  start : AnalyticOnNhd ℂ X (ball (-1) ρ)
  finish : ∀ t ∈ J, AnalyticOnNhd ℂ (fun u => H u t) (ball (-1) ρ)
  heights : ∀ u ∈ ball (-1:ℂ) ρ, ContinuousOn (H u) J
  x : ∀ u ∈ ball (-1:ℂ) ρ, 4*K * ‖readout G u (X u) - D‖ ≤ D
  y : ∀ u ∈ ball (-1:ℂ) ρ, ∀ t ∈ J, 4*K * ‖readout G u (H u t) + D‖ ≤ D
  step : ∀ u ∈ ball (-1:ℂ) ρ, horn G u (H u t₀) = H u t₁

variable {t₀ t₁ : ℝ}

theorem Ports.markings (h : Ports K D ρ J t₀ t₁ G X H)
    (d : Data n l C δ Y G) (hr : ρ ≤ δ) :
    Marks K D ρ J t₀ t₁ (base G) (scaled X) (scaledEnd H) := by
  have hh {a : ℂ} (ha : a ∈ ball (0:ℂ) ρ) : phaseOf a ∈ ball (-1:ℂ) δ :=
    ball_subset_ball hr (centered.mpr ha)
  refine ⟨h.pos,h.connected,h.lo,h.hi,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact (d.motion.normal.normal _ (hh ha)).based.base
  · intro p hp
    have hg : p.2 ∈ ball (0:ℂ) (1/2) :=
      ball_subset_ball (by norm_num [LeanLibrary.QuantitativeInverse.radius]) hp.2
    exact (d.motion.normal.common_disk (phaseOf p.1,p.2) ⟨hh hp.1,hg⟩).comp
      (f := fun q : ℂ × ℂ => (phaseOf q.1,q.2))
      (((regular_phase p.1).comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)
  · intro a ha
    rw [← rotate]
    exact d.small _ (hh ha)
  · intro a ha
    exact analyticAt_const.mul ((h.start _ (centered.mpr ha)).comp (regular_phase a))
  · intro t ht a ha
    exact analyticAt_const.mul ((h.finish t ht _ (centered.mpr ha)).comp (regular_phase a))
  · intro a ha
    exact continuousOn_const.mul (h.heights _ (centered.mpr ha))
  · exact fun _ ha => h.x _ (centered.mpr ha)
  · exact fun _ ha => h.y _ (centered.mpr ha)
  intro a ha
  rw [scaledEnd,transition,h.step _ (centered.mpr ha)]
  rfl

end LeanLibrary.ScaledHornProjection
