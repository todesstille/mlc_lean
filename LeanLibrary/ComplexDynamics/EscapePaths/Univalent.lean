module

public import LeanLibrary.ComplexDynamics.EscapePaths.Large

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

theorem Branch.re_le_of_period (h : Branch F D k g r) (s : Sheet F D) (hperiod : ∀ τ : ℝ, 0 < τ → (∀ z ∈ high r, g (z+τ) = g z) → False)
    (hu : u ∈ high r) (hw : w ∈ high r) (he : g u = g w) : w.re ≤ u.re := by
  by_contra! hlt
  have hh : target u = target w := by
    rw [← (h.sol u hu).2,← (h.sol w hw).2,he]
  have hi : u.im = w.im := by
    have H := congrArg norm hh
    rw [target_norm,target_norm,Real.exp_injective.eq_iff] at H
    exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) H
  let τ := w.re-u.re
  have hτ : u + (τ:ℂ) = w := by apply Complex.ext <;> simp [τ,hi]
  have ht (z : ℂ) : target (z+τ) = target z := by
    rw [show z + (τ:ℂ) = (z-u)+w by rw [← hτ]; ring]
    have aux (a b : ℂ) : target (a+b) = target a * target b := by
      rw [target,target,target,neg_add,turn,turn,turn,mul_add,Complex.exp_add]
    rw [aux,← hh,← aux,sub_add_cancel]
  let G (z : ℂ) := g (z+τ)
  have hc : AnalyticOnNhd ℂ G (high r) := fun z hz =>
    (h.hol (z+τ) (by simpa [high] using hz)).comp (f := fun z : ℂ => z+τ) (analyticAt_id.add analyticAt_const)
  have hs : G =ᶠ[𝓝 u] g := by
    have hx := (h.exit hu).simple s
    obtain ⟨U,hU,hI⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (s.analytic (h.exit hu).before le_rfl)).mpr hx
    have hg : G u = g u := by unfold G; rw [hτ,he]
    filter_upwards [(high_open r).mem_nhds hu,(h.hol _ hu).continuousAt.preimage_mem_nhds hU,
      (hc _ hu).continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (G u) by rw [hg]; exact hU)]
      with z hz hz' hz''
    apply hI hz'' hz'
    exact ((h.sol _ (show z+τ ∈ high r by simpa [high] using hz)).2.trans (ht z)).trans
      (h.sol z hz).2.symm
  exact hperiod τ (sub_pos.mpr hlt) (fun _ hz =>
    hc.eqOn_of_preconnected_of_eventuallyEq h.hol (high_convex r).isPreconnected hu hs hz)

theorem Branch.re_le (h : Branch F D k g r) (s : Sheet F D) (hd : NoPuncture D)
    (hu : u ∈ high r) (hw : w ∈ high r) (he : g u = g w) : w.re ≤ u.re :=
  h.re_le_of_period s (fun _ => h.nonperiodic s hd) hu hw he

/-- No nontrivial deck stabilizer. The solution is univalent on the
entire half-plane, with no restriction on the exit time. -/
theorem Branch.univalent_of_period (h : Branch F D k g r) (s : Sheet F D) (hperiod : ∀ τ : ℝ, 0 < τ → (∀ z ∈ high r, g (z+τ) = g z) → False) :
    InjOn g (high r) := by
  intro u hu w hw he
  have hh : target u = target w := by
    rw [← (h.sol u hu).2,← (h.sol w hw).2,he]
  have H := congrArg norm hh
  rw [target_norm,target_norm,Real.exp_injective.eq_iff] at H
  exact Complex.ext ((h.re_le_of_period s hperiod hw hu he.symm).antisymm (h.re_le_of_period s hperiod hu hw he))
    (mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) H)

theorem Branch.univalent (h : Branch F D k g r) (s : Sheet F D) (hd : NoPuncture D) :
    InjOn g (high r) :=
  h.univalent_of_period s (fun _ => h.nonperiodic s hd)

end LeanLibrary.EscapePaths
