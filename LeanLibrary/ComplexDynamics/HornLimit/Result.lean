module

public import LeanLibrary.ComplexDynamics.HornLimit.Motion

/-! HornLimit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornLimit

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

/-- The uniform limit near the center used in Kapiamba v1, §5.1.
This includes the point 1 and every compact in the indicated part
of the full projected domain. -/
theorem uniform {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ fieldOfView)
    (hC : 0 < C) (hδ : 0 < δ)
    (hh : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) ε,
      ∀ z ∈ K, ‖horn (Q n) u z - renorm z‖ < r := by
  refine uniformize hδ ?_ hh
  intro d p b
  exact LeanLibrary.AnalyticMotion.uniform hc (fun _ hz => moves b hC (hk hz)) hr

theorem on_disk (hC : 0 < C) (hδ : 0 < δ)
    (hh : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) ε,
      horn (Q n) u 0 = 0 ∧ HasDerivAt (horn (Q n) u) (turn u) 0 ∧
      deriv (deriv (horn (Q n) u)) 0 ≠ 0 ∧
      ‖deriv (deriv (horn (Q n) u)) 0 - deriv (deriv renorm) 0‖ < r ∧
      ∀ z ∈ insert (1:ℂ) (closedBall 0 (1/2)), ‖horn (Q n) u z - renorm z‖ < r := by
  refine uniformize hδ ?_ hh
  intro d p b
  have hc := (isCompact_closedBall (0:ℂ) (1/2)).insert (1:ℂ)
  have hk : insert (1:ℂ) (closedBall 0 (1/2)) ⊆ fieldOfView :=
    insert_subset mark_one ((closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1)).trans unit)
  obtain ⟨hl,hn⟩ := quadratic b hC
  filter_upwards [b.data,b.member,hn,Metric.tendsto_nhds.mp hl r hr,
    LeanLibrary.AnalyticMotion.uniform hc (fun _ hz => moves b hC (hk hz)) hr]
      with i hi hu hne he ht
  rw [dist_eq_norm] at he
  exact ⟨(hi.multiplier hu).1,(hi.multiplier hu).2,hne,he,ht⟩

end LeanLibrary.HornLimit
