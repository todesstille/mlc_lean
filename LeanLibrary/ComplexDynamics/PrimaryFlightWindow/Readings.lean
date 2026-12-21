module

public import LeanLibrary.ComplexDynamics.PrimaryFlightWindow.Compacts

/-! PrimaryFlightWindow — Readings. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryFlightWindow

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

open LeanLibrary.PhysicalFlightMarks LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.RayExceptions LeanLibrary.UnitFractionOrbit LeanLibrary.SuccessiveCharts
open LeanLibrary.ParameterRays
variable {S T : Set ℂ} {i j : ℕ} {R : ℝ}

def Safe (n l m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (u : ℂ)
    (K D R : ℝ) (z s : ℂ) :=
  RootPetal.ready n l m C δ Y u z ∧ ‖clock n m C δ Y u z‖ ≤ R ∧
  printMark n m C δ Y u z ∈ ball (0:ℂ) (3/2) ∧
  4*K * ‖readout G u (printMark n m C δ Y u z) - s‖ ≤ D

theorem transfer (hK : 0 < K) (hz : z ∈ zone K D w)
    (hr : ‖coord z‖ ≤ R)
    (hs : RootPetal.ready n l m C δ Y u z)
    (ha : dist (clock n m C δ Y u z) (coord z) < min (1/2) (D/(8*K)))
    (hb : dist (printMark n m C δ Y u z) (mark z) < min (1/2) (D/(8*K)))
    (hc : dist (readout G u (printMark n m C δ Y u z)) (time (mark z)) < min (1/2) (D/(8*K))) :
    Safe n l m C δ Y G u K D (R+1) z w := by
  obtain ⟨_,hh,hg⟩ := hz
  rw [dist_eq_norm,lt_min_iff] at ha hb hc
  refine ⟨hs,?_,mem_ball_zero_iff.mpr ?_,?_⟩
  · linarith [norm_sub_norm_le (clock n m C δ Y u z) (coord z)]
  · linarith [norm_sub_norm_le (printMark n m C δ Y u z) (mark z)]
  have he := (lt_div_iff₀ (by positivity)).mp hc.2
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (readout G u (printMark n m C δ Y u z)) (time (mark z)) w
  linarith [mul_le_mul_of_nonneg_left ht hK.le]

theorem readings (hK : 0 < K) (hD : 0 < D) (hS : IsCompact S) (hT : IsCompact T)
    (hs : S ⊆ zone K D D) (ht : T ⊆ zone K D (-D)) (hC : 0 < C) (hδ : 0 < δ)
    (hd : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) :
    ∃ (m : ℕ) (R : ℝ), 0 ≤ R ∧ ∃ r > 0, r ≤ δ ∧
      ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r,
        (∀ z ∈ S, Safe n l m C δ (P n) (Q n) u K D R z D) ∧
        (∀ z ∈ T, Safe n l m C δ (P n) (Q n) u K D R z (-D)) := by
  have hb : S ∪ T ⊆ basin := union_subset (fun _ hz => (hs hz).1) (fun _ hz => (ht hz).1)
  have hc := hS.union hT
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn
    (LavaursAccess.incoming_analytic.continuousOn.mono hb)
  obtain ⟨m,hm⟩ := (HornReciprocal.compact hc hb).exists
  obtain ⟨r,hr,h₁,h₂⟩ := hm hC hδ hd (min (1/2) (D/(8*K))) (by positivity)
  refine ⟨m,max R 0+1,by positivity,r,hr,h₁,?_⟩
  filter_upwards [h₂] with n hn u hu
  have h {w z : ℂ} (hz : z ∈ S ∪ T) (hw : z ∈ zone K D w) :
      Safe n l m C δ (P n) (Q n) u K D (max R 0+1) z w := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hn u hu z hz
    exact transfer hK hw ((hR z hz).trans (le_max_left _ _)) h₁ h₂ h₃ h₄
  exact ⟨fun _ hz => h (Or.inl hz) (hs hz),fun _ hz => h (Or.inr hz) (ht hz)⟩

end LeanLibrary.PrimaryFlightWindow
