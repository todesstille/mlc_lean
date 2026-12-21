module

public import LeanLibrary.ComplexDynamics.OppositeDepths.Linear

/-! OppositeDepths — Arcs. -/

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

theorem late_arcs (m : ℕ) {S : Set ℂ} (hs : S ∈ 𝓝[≠] (0:ℂ)) :
    ∀ᶠ n in atTop, ∀ v, imageLink (2^m) n v ∈ S := by
  obtain ⟨B⟩ := exists_access
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp hs
  let s := max B.cut (‖B.a‖/r)
  filter_upwards [full_arcs m B s] with n hn v
  have hh := hn v
  have he := B.punctured (le_max_left _ _) hh
  refine hb ⟨mem_ball_zero_iff.mpr ?_,he⟩
  have hg := lt_of_le_of_lt (le_max_right B.cut (‖B.a‖/r))
    (show s < (B.a / imageLink (2^m) n v).re from hh)
  have ht := hg.trans_le (re_le_norm _)
  rw [norm_div,div_lt_div_iff₀ hr (norm_pos_iff.mpr he)] at ht
  exact lt_of_mul_lt_mul_left ht (norm_nonneg _)

theorem outgoing (m : ℕ) (hK : 0 < K) :
    ∀ᶠ n in atTop, ∀ v, K * ‖time (imageLink (2^m) n v) + n‖ < n := by
  have hp : (2:ℤ)^m ≠ 0 := pow_ne_zero m two_ne_zero
  have hc (i : ℕ) : Continuous (fun v => -time (imageLink (2^m) i v)) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hn : imageLink (2^m) i v ≠ 0 := turns_nz _
    exact ((transit_analytic HornReciprocal.unit hn).continuousAt.comp
      (continuous_link hp i).continuousAt).neg
  have he := linear hc (fun ε hε => ?_) hK
  · filter_upwards [he] with n hn v
    have hh := hn v
    rw [← neg_add',norm_neg] at hh
    exact hh
  have ht := Metric.tendsto_nhds.mp movement ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (late_arcs m ht)] with i hi v
  have hh : dist (time (full (imageLink (2^m) (i+1) v)) -
    time (imageLink (2^m) (i+1) v)) 1 < ε := hi v
  rw [dist_eq_norm,carries_link hp] at hh
  simpa only [neg_sub_neg] using hh

end LeanLibrary.OppositeDepths
