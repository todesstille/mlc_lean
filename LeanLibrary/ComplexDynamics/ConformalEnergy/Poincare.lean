module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Gradient
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! ConformalEnergy — Poincare. -/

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

/-- The same explicit Poincaré constant works on complex domains. -/
theorem poincare (hb : (Ω : Set ℂ) ⊆ ball x r) {u : W1p volume Ω p}
    (hu : u ∈ w1p0Submodule volume Ω p) : ‖u‖ ≤ (2*r+1) * ‖W1p.gradient u‖ := by
  let e := Complex.orthonormalBasisOneI.repr.toAffineIsometryEquiv.symm
  let U : Opens (EuclideanSpace ℝ (Fin (1+1))) :=
    ⟨e ⁻¹' (Ω : Set ℂ),Ω.isOpen.preimage e.continuous⟩
  have he : (U : Set _) = e ⁻¹' (Ω : Set ℂ) := rfl
  have he' : (Ω : Set ℂ) = e.symm ⁻¹' (U : Set _) := by
    ext z
    simp [he]
  have hs : (U : Set _) ⊆ ball (e.symm x) r := by
    intro z hz
    rw [mem_ball,← e.isometry.dist_eq,e.apply_symm_apply]
    exact hb hz
  let v := W1p.compAffineIsometryEquivL e he u
  have hv := W1p.compAffineIsometryEquivL_mem_w1p0Submodule e he hu
  have ha : ‖u‖ ≤ ‖v‖ := by
    have ha := W1p.norm_compAffineIsometryEquivL_le e.symm he' v
    rwa [show W1p.compAffineIsometryEquivL e.symm he' v = u from
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e he he' u] at ha
  have hg : ‖W1p.gradient v‖ = ‖W1p.gradient u‖ :=
    W1p.norm_gradient_compAffineIsometryEquivL e he u
  refine (ha.trans (W1p.norm_le_norm_value_add_norm_gradient v)).trans ?_
  rw [← hg,add_mul,one_mul]
  exact add_le_add_left (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hs hv) _

theorem on_tests (h : ConformalOn f Ω Δ) (hb : (Ω : Set ℂ) ⊆ ball x r)
    (φ ψ : TestFunction Δ ℝ ⊤) :
    dist (W1p.ofTestFunctionₗ volume Ω 2 (pull h φ)) (W1p.ofTestFunctionₗ volume Ω 2 (pull h ψ)) ≤
      (2*r+1) * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Δ 2 (φ-ψ))‖ := by
  rw [dist_eq_norm,← map_sub,← pull_sub,← invariance h]
  apply poincare hb
  rw [← SetLike.mem_coe,coe_w1p0Submodule]
  exact subset_closure ⟨_,rfl⟩

end LeanLibrary.ConformalEnergy
