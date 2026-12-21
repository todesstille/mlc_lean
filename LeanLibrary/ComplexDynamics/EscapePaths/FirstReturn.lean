module

public import LeanLibrary.ComplexDynamics.EscapePaths.Landing

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

/-- For the quadratic horn one height works simultaneously for every
length and every choice of starting parameter. This is the outgoing
part of the transfer from k+1 to k, before the return along a fixed path. -/
theorem first_return :
    ∃ r : ℝ, ∃ H ≥ r+1, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im →
      v ∈ Fiber lower lowerDomain (target u) (k+1) →
      ∃ (g L Y : ℂ → ℂ) (c w : ℂ), Branch lower lowerDomain k g r ∧
        g u = v ∧ InjOn g (high r) ∧
        Logarithm L r ∧ (∀ z ∈ high r, target (L z) = g z) ∧
        Inverse lower lowerDomain Y ∧ Lands Y c ∧ c ∉ lowerDomain ∧
        (∀ X : ℝ, mark lower k (g (u+X)) = Y (shifted L u X)) ∧
        Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 w) ∧
        w ∈ Fiber lower lowerDomain c k ∧ deriv (mark lower k) w ≠ 0 := by
  obtain ⟨r,hr⟩ := lower_sheet.threshold
  obtain ⟨H,hH,h⟩ := lower_sheet.shorten_uniform lower_disks lower_no_puncture
    (fun _ => first_lands) r
  refine ⟨r,H,hH,?_⟩
  intro k u v hu hv
  obtain ⟨g,hg,h0⟩ := lower_sheet.branch lower_disks hr
    (show u ∈ high r from show r < u.im by linarith) hv
  obtain ⟨L,Y,c,w,h1⟩ := h hg u hu
  exact ⟨g,L,Y,c,w,hg,h0,hg.univalent lower_sheet lower_no_puncture,h1⟩

end LeanLibrary.EscapePaths
