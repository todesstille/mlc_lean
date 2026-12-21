module

public import LeanLibrary.ComplexDynamics.HornReciprocal.Scale

/-! HornReciprocal — Convergence. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornReciprocal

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

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

theorem scale_limit (b : Run d p l C δ P Q) (hC : 0 < C) :
    Tendsto (fun i => scale (Q i) (p i)) atTop (𝓝 limitCoeff) := by
  have he : turn (-1) = 1 := by
    simpa [phaseOf,turn_jet.2.1] using rotate 0
  have ht := (turn_jet.1 (-1) trivial).continuousAt.tendsto.comp b.central
  rw [he] at ht
  have hh := (HornLimit.quadratic b hC).1
  rw [second] at hh
  have hs := (hh.div_const 2).div (ht.pow 2) (by norm_num)
  rw [show 2*limitCoeff/2 / (1:ℂ)^2 = limitCoeff by ring] at hs
  refine hs.congr' ?_
  filter_upwards [b.data,b.member] with i hi hu
  simp only [Pi.div_apply,comp_apply,proj_jet hi hu]
  have := turns_nz (p i)
  field_simp

theorem uniform_scale (hC : 0 < C) (hδ : 0 < δ)
    (hh : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) ε,
      dist (scale (Q n) u) limitCoeff < r := by
  refine uniformize hδ ?_ hh
  intro d p b
  exact Metric.tendsto_nhds.mp (scale_limit b hC) r hr

end LeanLibrary.HornReciprocal
