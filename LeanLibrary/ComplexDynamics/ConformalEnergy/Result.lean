module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Transfer
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! ConformalEnergy — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConformalEnergy

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open LeanLibrary.ConformalPullback LeanLibrary.Beltrami
variable {f : ℂ → ℂ} {Δ Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

open LeanLibrary.DiskTrace

theorem inverse (h : ConformalOn f Ω Δ) :
    ConformalOn (invFunOn f (Ω : Set ℂ)) Δ Ω := by
  have ha := conformal_inverse h
  have hm := h.bijective.surjOn.mapsTo_invFunOn
  have hi := h.bijective.invOn_invFunOn
  refine ⟨h.target,h.source,ha,?_,hm,hi.2.injOn,fun z hz => ?_⟩
  · intro y hy
    have hn := h.regular _ (hm hy)
    have hd := HasDerivAt.of_local_left_inverse (ha y hy).continuousAt
      (h.analytic _ (hm hy)).differentiableAt.hasDerivAt hn
      (Eventually.mono (h.target.mem_nhds hy) (fun _ hw => hi.2 hw))
    rw [hd.deriv]
    exact inv_ne_zero hn
  · exact ⟨f z,h.bijective.mapsTo hz,hi.1 hz⟩

theorem push_given (h : ConformalOn f Δ Ω) (hb : IsBounded (Ω : Set ℂ))
    {u : W1p volume Δ 2} {v : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Δ 2)
    (hv : W1p.value u =ᵐ[volume.restrict (Δ : Set ℂ)] W1p.value v ∘ f) :
    v ∈ w1p0Submodule volume Ω 2 ∧ ‖W1p.gradient v‖ = ‖W1p.gradient u‖ := by
  apply transfer_given (inverse h) hb hu
  filter_upwards [pull_ae (inverse h) hv,ae_restrict_mem h.target.measurableSet] with z hz he
  simpa only [comp_apply,h.bijective.invOn_invFunOn.2 he] using hz.symm

/-- Exact trace criterion transported through any conformal map of a disk
onto a bounded domain, including nonsmooth tips. -/
theorem disk_criterion (hr : 0 < r) (h : ConformalOn f (disk x r) Ω)
    (hb : IsBounded (Ω : Set ℂ))
    {a b : W1p volume (disk x r) 2} {u v : W1p volume Ω 2}
    (ha : W1p.value a =ᵐ[volume.restrict (ball x r)] W1p.value u ∘ f)
    (hb' : W1p.value b =ᵐ[volume.restrict (ball x r)] W1p.value v ∘ f) :
    boundary (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x hr a = boundary (by norm_num) x hr b ↔
      u - v ∈ w1p0Submodule volume Ω 2 ∧
        ‖W1p.gradient (u-v)‖ = ‖W1p.gradient (a-b)‖ := by
  have he : W1p.value (a-b) =ᵐ[volume.restrict (disk x r : Set ℂ)] W1p.value (u-v) ∘ f := by
    filter_upwards [W1p.value_sub_ae a b,ha,hb',pull_ae h (W1p.value_sub_ae u v)]
      with z hz h₁ h₂ h₃
    simp only [comp_apply] at *
    simp only [hz,h₃,Pi.sub_apply,h₁,h₂]
  rw [same_iff]
  exact ⟨fun ht => push_given h hb ht he,fun ht =>
    (transfer_given h (show IsBounded (disk x r : Set ℂ) from isBounded_ball) ht.1 he).1⟩

end LeanLibrary.ConformalEnergy
