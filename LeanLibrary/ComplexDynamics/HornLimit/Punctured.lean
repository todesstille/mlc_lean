module

public import LeanLibrary.ComplexDynamics.HornLimit.Return

/-! HornLimit — Punctured. -/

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

theorem shifted_basin (hx : trace x ∈ basin) (k : ℕ) :
    trace (x+k) ∈ basin := by
  obtain ⟨i,hi⟩ := ((goes_right hx).comp (tendsto_add_atTop_nat k)).eventually
    (eventually_gt_atTop 1) |>.exists
  refine ⟨i,?_⟩
  rw [← LeanLibrary.HornNormalization.later,add_assoc,add_comm (k:ℂ),
    ← Nat.cast_add,LeanLibrary.HornNormalization.later]
  exact hi

theorem nonzero (b : Run d p l C δ P Q) (hC : 0 < C)
    (hx : trace x ∈ basin) (ht : turn x ∈ ball (0:ℂ) (3/2)) :
    Joint (fun i => horn (Q i) (p i)) (turn x) (renorm (turn x)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-x.re)
  let t := x+(k:ℂ)+1
  have he : turn t = turn x := by
    unfold t
    rw [add_assoc,← Nat.cast_succ,turn_shift]
  have hr : 1 < t.re := by
    unfold t; rw [add_re,add_re,one_re,natCast_re];linarith
  have hy : trace (t-1) ∈ basin := by
    unfold t; rw [add_sub_cancel_right];exact shifted_basin hx k
  have h := through_horn b hC hr hy (by rwa [he])
  have hg : renorm (turn x) = mark (trace (t-1)) := by
    rw [← turn_shift x k,semiconjugacy (shifted_basin hx k),
      LeanLibrary.HornRamification.turn_horn,mark]
    unfold t;rw [add_sub_cancel_right]
  obtain ⟨g,hg₀,hg',hg''⟩ := local_section t
  rw [he] at hg₀ hg' hg''
  have hy' : Tendsto (fun q : ℕ × ℂ => g q.2) (along (turn x)) (𝓝 t) :=
    hg₀ ▸ (hg'.continuousAt.tendsto.comp point_limit)
  rw [hg]
  apply (h.eval index_limit hy').congr'
  filter_upwards [point_limit.eventually hg''] with q hq
  rw [hq]

end LeanLibrary.HornLimit
