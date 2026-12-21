module

public import LeanLibrary.ComplexDynamics.OppositeDepths.Result

/-! Physical data sufficient for the entire terminal tail. -/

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

/-- The window occupies exactly one period of the height clock. -/
def startHeight (n j : ℕ) := (factor n (j+3))⁻¹

theorem height_pos (n j : ℕ) : 0 < startHeight n j := by
  unfold startHeight factor; positivity

theorem first_period (hn : 0 < n) :
    periodicDirection (n+1) (label id 1 n) := by
  simp only [label,id_eq,Int.cast_one,one_mul]
  exact RayDescent.side_period (by omega) (mem_insert _ _)

theorem endpoints {h : ℝ} (hb : PeriodicWindow.segment (j+2) 1 1 1 T n u)
    (ht : h ∈ PhysicalFlightMarks.interval n (startHeight n j)) :
    ExternalPotential.potential (plane n u) 0 < h ∧ goal n (label id 1 n) u h ∈ T := by
  have hh : factor n (j+3) = factor n (j+2)*2^(n+1) := by
    unfold factor;rw [← pow_add];congr 1
  have hf : 0 < factor n (j+3) := by unfold factor;positivity
  have hg : 0 < factor n (j+2) := by unfold factor;positivity
  apply hb
  · have he := mul_le_mul_of_nonneg_left ht.1 hf.le
    rwa [startHeight,mul_inv_cancel₀ hf.ne'] at he
  have he := mul_le_mul_of_nonneg_left ht.2 hg.le
  rwa [← mul_assoc,← hh,startHeight,mul_inv_cancel₀ hf.ne'] at he

theorem both_compacts (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ S T : Set ℂ, IsCompact S ∧ IsCompact T ∧
      S ⊆ zone K j j ∧ T ⊆ zone K j (-j) ∧ ∃ r > (0:ℝ),
      ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, PhysicalFlightMarks.initial n j u ∈ S ∧
      PeriodicWindow.segment (j+2) 1 1 1 T n u := by
  filter_upwards [entry hK,OppositeDepths.exit hK] with j hi ho
  obtain ⟨S,hS,h₁,r,hr,he⟩ := hi
  obtain ⟨T,hT,h₂,r',hr',he'⟩ := ho
  refine ⟨S,T,hS,hT,h₁,h₂,min r r',lt_min hr hr',?_⟩
  filter_upwards [he,he'] with n hn hn' u hu
  exact ⟨hn _ (ball_subset_ball (min_le_left _ _) hu),
    hn' _ (ball_subset_ball (min_le_right _ _) hu)⟩

end LeanLibrary.PrimaryFlightWindow
