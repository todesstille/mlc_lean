module

public import LeanLibrary.ComplexDynamics.TransitSlit.Direction

/-! TransitSlit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitSlit

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

open LeanLibrary.ParabolicCorrespondence

open LeanLibrary.LogarithmicRotation LeanLibrary.CylinderProjection
variable {ε δ : ℝ} {β : ℂ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity LeanLibrary.LiftIncrement
open LeanLibrary.AnalyticMotion
variable {α σ : ℕ → ℂ} {d : ℕ → ℕ} {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ}

/-- The order of the estimates is uniform over the orbits. The entrance
and exit points may be chosen *after* the parameter. -/
theorem exclusion (he : 0 < ε) (hl : ε ≤ 1) (ha : Tendsto α atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, α n ≠ 0) (hb : ∀ᶠ n in atTop, ‖(d n:ℂ) - (α n)⁻¹‖ ≤ B)
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n => I*(σ n/α n)*β) atTop (𝓝 (c:ℂ))) :
    ∀ᶠ n in atTop, ∀ (W : ℕ → ℂ) (m : ℕ), forward ε (W 0) →
      forward ε ((α n)⁻¹-W m) → (∀ i < m, ‖W (i+1)-W i-1‖ ≤ 1/4) →
      ∀ j ≤ m, ∀ r > (0:ℝ), β*tau (α n) (σ n) (W j) ≠ (r:ℂ)*I := by
  have hh := matched ha hn hb
  have hd : Tendsto (fun n => (d n:ℂ) * α n) atTop (𝓝 ((1:ℝ):ℂ)) := by simpa using hh
  have hs : Tendsto (fun n => (d n:ℂ) * (I*σ n*β)) atTop (𝓝 (c:ℂ)) := by
    have H := hh.mul ht
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [hn] with n h
    field_simp
  filter_upwards [horizontal one_pos (by positivity : 0 < ε/4) hd,
    horizontal hc (by positivity : 0 < ε/2) hs] with n hi hu
  intro W m h₁ h₂ hf j hj r hr
  exact avoids_slit he hl hi.1 hi.2 (passage he hl h₁ h₂ hf j hj) hu.1 hu.2 hr

/-- Kapiamba (v1), Lemma 6.8, in the normalized near-parabolic family.
The slit is determined by the limiting quadratic coefficient. -/
theorem family (he : 0 < ε) (hl : ε ≤ 1) (hf : f ∈ baseClass)
    (ha : Tendsto α atTop (𝓝 0)) (hi : ∀ᶠ n in atTop, Input (g n) (α n))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0)
    (hb : ∀ᶠ n in atTop, ‖(d n:ℂ) - (α n)⁻¹‖ ≤ B) :
    ∀ᶠ n in atTop, ∀ (W : ℕ → ℂ) (m : ℕ), forward ε (W 0) →
      forward ε ((α n)⁻¹-W m) → (∀ i < m, ‖W (i+1)-W i-1‖ ≤ 1/4) →
      ∀ j ≤ m, ∀ r > (0:ℝ),
        coeff f*tau (α n) (fixedPt (g n) (α n)) (W j) ≠ (r:ℂ)*I := by
  have h := ((CompactReentry.ratio_limit hf ha hi hm).const_mul I).mul_const (coeff f)
  have heq : I*(-kappa/coeff f)*coeff f = ((2*Real.pi:ℝ):ℂ) := by
    rw [mul_assoc,div_mul_cancel₀ _ (coeff_ne hf),kappa]
    push_cast
    linear_combination -(2*(Real.pi:ℂ))*I_sq
  rw [heq] at h
  exact exclusion he hl ha (hi.mono fun _ h => h.nonzero) hb (by positivity) h

end LeanLibrary.TransitSlit
