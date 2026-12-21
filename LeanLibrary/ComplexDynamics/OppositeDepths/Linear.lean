module

public import LeanLibrary.ComplexDynamics.HornReciprocal.Result

/-! A common depth for the two real physical markings. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OppositeDepths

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
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal

open LeanLibrary.PathLimits LeanLibrary.PeriodicAnchor LeanLibrary.RepellingAccess
open LeanLibrary.FirstAccess

/-- Uniform linear growth from uniform convergence of the differences.
There is no summability assumption on the latter. -/
theorem linear {E : Type*} [TopologicalSpace E] [CompactSpace E]
    {g : ℕ → E → ℂ} (hg : ∀ i, Continuous (g i))
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ v, ‖g (n+1) v - g n v - 1‖ < ε)
    (hK : 0 < K) : ∀ᶠ n in atTop, ∀ v, K * ‖g n v - n‖ < n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (1/(2*K)) (by positivity))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hg N).sub (continuous_const (y := (N:ℂ)))).continuousOn
  have hh (n : ℕ) (hn : N ≤ n) (v : E) : K * ‖g n v - n‖ ≤ K*B + (n:ℝ)/2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h₀ : ‖g N v - N‖ ≤ B := hB v trivial
      linarith [mul_le_mul_of_nonneg_left h₀ hK.le,Nat.cast_nonneg (α := ℝ) N]
    | succ i hi ih =>
      have ht := (lt_div_iff₀ (by positivity)).mp (hN i hi v)
      rw [Nat.cast_succ,Nat.cast_succ,show g (i+1) v-((i:ℂ)+1) =
        (g i v-i)+(g (i+1) v-g i v-1) by ring]
      linarith [mul_le_mul_of_nonneg_left (norm_add_le (g i v-i) (g (i+1) v-g i v-1)) hK.le]
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*K*B))]
    with n hn hl v
  linarith [hh n hn v]

theorem incoming (hK : 0 < K) :
    ∀ᶠ n in atTop, K * ‖time (mark ((lavaurs (-1))^[n] 0)) - n‖ < n := by
  have he := linear (g := fun n (_ : Unit) => time (full^[n] 1))
    (fun _ => continuous_const) (fun ε hε => ?_) hK
  · filter_upwards [he] with n hn
    rw [mark,(HornAttraction.transit n).2,critical_iterate]
    exact hn ()
  have ht := tendsto_nhdsWithin_iff.mpr ⟨critical_limit,
    Eventually.of_forall (fun n => show full^[n] 1 ∈ ({0} : Set ℂ)ᶜ from crit_ne_zero n)⟩
  filter_upwards [Metric.tendsto_nhds.mp (movement.comp ht) ε hε] with n hn v
  rw [iterate_succ_apply']
  rw [dist_eq_norm] at hn
  exact hn

end LeanLibrary.OppositeDepths
