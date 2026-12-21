module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Sector

/-! ProjectedBand — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProjectedBand

open Complex Function Set Filter Metric Topology

open LeanLibrary.ExternalBand LeanLibrary.PhysicalFlightMarks LeanLibrary.RootPetal
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledIteration LeanLibrary.HolomorphicCollar LeanLibrary.LiftedHorn

variable {c u v w z x : ℂ} {n l m q M : ℕ} {Y G : ℂ → ℂ → ℂ}
variable {C δ K h R D ρ t : ℝ} {S A : Set ℂ}
open LeanLibrary.PrimaryFlightWindow
open LeanLibrary.PerturbedRayWindow LeanLibrary.ScaledHornProjection
variable {τ : ℝ}
open LeanLibrary.SuccessiveCharts

/-- For all sufficiently deep choices of M, an aperture and a
parameter radius chosen before the primary period suffice for the
whole sector. The open neighborhoods beyond its edges may depend on n. -/
theorem projected (hK : 0 < K) :
    ∀ᶠ M : ℕ in atTop, ∃ l m C δ ρ R, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∃ τ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ Y G,
        let v := label id 1 n
        let h := startHeight n M
        let S := sector n h τ
        let Ψ := chart n m C δ Y v
        Frame n l m M C δ Y G v h ρ K M R ∧
        Window n l m C δ Y G v h ρ K M R S ∧
        Family (horn G) (factor n) (ball (-1:ℂ) ρ) S Ψ ∧
        (∀ u ∈ ball (-1:ℂ) ρ, ∀ z ∈ S, 4*K * ‖readout G u (Ψ u z) + M‖ ≤ M) ∧
        ∃ B T, IsOpen B ∧ IsOpen T ∧ closedBall (-1:ℂ) (ρ/2) ⊆ B ∧
          S ⊆ T ∧ Family (horn G) (factor n) B T Ψ ∧
          ∀ u ∈ B, ∀ z ∈ T, u ∈ ball (-1:ℂ) ρ ∧ potential (plane n u) 0 < z.re ∧
            ready n l m C δ Y u (raw n v u z) ∧ Ψ u z ∈ ball (0:ℂ) (3/2) := by
  filter_upwards [wide hK] with M hM
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',τ,hτ,hn⟩ := hM
  refine ⟨l,m,C,δ,ρ,R,hρ,hρ',τ,hτ,?_⟩
  filter_upwards [hn] with n hh
  obtain ⟨Y,G,g,hS⟩ := hh
  refine ⟨Y,G,g,hS,cylinder g hS,?_,
    open_band g hS (sector_compact g.ht hτ n) (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith))⟩
  intro u hu z hz
  have ha := (hS.safe u hu z hz).2.2.2
  rw [sub_neg_eq_add] at ha
  exact ha

end LeanLibrary.ProjectedBand
