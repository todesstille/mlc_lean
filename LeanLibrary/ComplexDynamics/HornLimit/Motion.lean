module

public import LeanLibrary.ComplexDynamics.HornLimit.Center

/-! HornLimit — Motion. -/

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

theorem open_field : IsOpen fieldOfView :=
  LeanLibrary.HornRamification.projected_open.inter isOpen_ball

theorem unit : ball (0:ℂ) 1 ⊆ fieldOfView :=
  subset_inter LeanLibrary.HornRamification.disk (ball_subset_ball (by norm_num))

theorem mark_one : (1:ℂ) ∈ fieldOfView := by
  refine ⟨Or.inr ?_,by norm_num [mem_ball]⟩
  simpa only [iterate_zero_apply] using LeanLibrary.HornAttraction.attraction.1 0

theorem moves (b : Run d p l C δ P Q) (hC : 0 < C) (hz : z ∈ fieldOfView) :
    Moves (fun i => horn (Q i) (p i)) renorm z := by
  refine ⟨LeanLibrary.HornRamification.projected_analytic _ hz.1,?_,
    (open_field.eventually_mem hz).mono fun _ hw => limit b hC hw⟩
  filter_upwards [index_limit.eventually (b.data.and b.member),
    point_limit.eventually (open_field.eventually_mem hz)] with q hq hw
  exact slice hq.1 hq.2 _ hw.2

theorem quadratic (b : Run d p l C δ P Q) (hC : 0 < C) :
    Tendsto (fun i => deriv (deriv (horn (Q i) (p i))) 0) atTop (𝓝 (deriv (deriv renorm) 0)) ∧
    ∀ᶠ i in atTop, deriv (deriv (horn (Q i) (p i))) 0 ≠ 0 := by
  have hh : Tendsto (fun i => deriv (deriv (horn (Q i) (p i))) 0) atTop
      (𝓝 (deriv (deriv renorm) 0)) :=
    (moves b hC (unit (mem_ball_self one_pos))).derivative.derivative.limit.eval
      tendsto_id tendsto_const_nhds
  exact ⟨hh,hh.eventually (eventually_ne_nhds LeanLibrary.HornAttraction.quadratic_germ)⟩

end LeanLibrary.HornLimit
