module

public import LeanLibrary.ComplexDynamics.TransitGreen.Strip

/-! TransitGreen — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitGreen

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

theorem strip :
    ∃ δ > 0, ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ a : ℂ, (N:ℝ) ≤ a⁻¹.re →
    |a⁻¹.im - Real.pi| ≤ δ →
      d < (2:ℝ)^a⁻¹.re * parameterHeight (param a) ∧
      (2:ℝ)^a⁻¹.re * parameterHeight (param a) < C := by
  obtain ⟨δ,hδ,d,hd,hl⟩ := lower
  obtain ⟨C,hC,hu⟩ := upper (Real.pi+δ)
  obtain ⟨N,hN⟩ := band (Real.pi+δ) (show 0 < d/2 by positivity)
  refine ⟨δ,hδ,d/2,by positivity,C+d/2,by positivity,N,?_⟩
  intro a ha hb
  have hh : |a⁻¹.im| ≤ Real.pi+δ := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith [Real.pi_pos],by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hN a ha hh)
  have he := hu (-a⁻¹) (by rwa [neg_im,abs_neg])
  have hf := hl (-a⁻¹) (by
    rw [neg_im,show -a⁻¹.im+Real.pi = -(a⁻¹.im-Real.pi) by ring,abs_neg]
    exact hb)
  constructor <;> linarith

theorem real_sample :
    0 < green base ∧
    Tendsto (fun n : ℕ => 2^n * parameterHeight (1/4 + (speed n:ℂ)^2)) atTop
      (𝓝 (green base)) := by
  refine ⟨positive_line on_real_line,(moving_green tendsto_id phase_limit).congr fun n => ?_⟩
  have he : angle n (realPhase n) = realAngle n := by simp [angle,realPhase]
  change scaled n (realPhase n) = _
  rw [scaled,plane,he,param,CardioidPortrait.cardioidParam,real_turn,realMultiplier]
  congr 2
  ring_nf
  simp [I_sq]

/-- At every vanishing rescaled height, a bounded converging phase
gives a nonescaping point of the limiting parabolic dynamical plane. -/
theorem zero_limit {ι : Type*} {l : Filter ι} [NeBot l] {d : ι → ℕ} {u : ι → ℂ}
    (hd : Tendsto d l atTop) (hu : Tendsto u l (𝓝 z))
    (hs : Tendsto (fun i => scaled (d i) (u i)) l (𝓝 0)) :
    trace z ∈ (quadraticPoly (1/4)).filledJuliaSet ∧ z.im ≠ -Real.pi := by
  have he := tendsto_nhds_unique (moving_green hd hu) hs
  refine ⟨?_,fun hz => (positive_line hz).ne' he⟩
  rw [← at_cusp]
  exact potential_zero.mp he

end LeanLibrary.TransitGreen
