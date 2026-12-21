module

public import LeanLibrary.ComplexDynamics.FlightSelection.Result

/-! Marked analytic families of genuine twisted maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlightMarks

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

open LeanLibrary.ReciprocalFlight LeanLibrary.FlightSelection
variable {F : ℂ → ℂ → ℂ} {X : ℂ → ℂ} {Y : ℂ → ℝ → ℂ}
variable {ρ t l r : ℝ} {e : ℂ} {J : Set ℝ} {N : ℕ}

theorem vertical (h : AnalyticAt ℂ (uncurry F) (a,z)) :
    AnalyticAt ℂ (uncurry (fun u => deriv (F u))) (a,z) := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)
  refine ((L.analyticAt _).comp h.fderiv).congr ?_
  filter_upwards [h.eventually_analyticAt] with p hp
  have ht := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have he := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun z => (p.1,z)) p.2 ht
  exact he.deriv.symm

theorem coefficient (h : AnalyticAt ℂ (uncurry F) (a,0))
    (hf : ∀ᶠ u in 𝓝 a, F u ∈ baseClass) :
    AnalyticAt ℂ (fun u => coeff (F u)) a := by
  have ht := (vertical (vertical h)).comp (f := fun u => (u,(0:ℂ)))
    (analyticAt_id.prod analyticAt_const)
  refine (ht.div_const (c := (2:ℂ))).congr ?_
  filter_upwards [hf] with u hu
  change deriv (deriv (F u)) 0 / 2 = coeff (F u)
  rw [coefficient_identity hu,coeff]
  ring

theorem reciprocal (h : AnalyticAt ℂ (uncurry F) (a,0))
    (hf : ∀ᶠ u in 𝓝 a, F u ∈ baseClass) (hx : AnalyticAt ℂ X a) (hn : X a ≠ 0) :
    AnalyticAt ℂ (fun u => transit (F u) (X u)) a :=
  (((coefficient h hf).mul hx).inv (mul_ne_zero (coeff_ne hf.self_of_nhds) hn)).neg

end LeanLibrary.MovingFlightMarks
