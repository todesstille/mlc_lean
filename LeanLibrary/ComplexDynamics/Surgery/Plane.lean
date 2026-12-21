module

public import LeanLibrary.ComplexDynamics.Beltrami.Result

/-! Plane charts with one distortion bound common to all disks and both directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

def Controlled (C : ℝ) (K : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ (V : Opens ℂ) (A : ℂ → ℂ →L[ℝ] ℂ), K ⊆ V ∧ ContinuousOn g V ∧ InjOn g V ∧
    HasWeakFDerivOn volume V g A ∧ MemLp A 2 (volume.restrict V) ∧
    0 ≤ C ∧ DistortionOn g A V C

theorem Controlled.qc {C : ℝ} {K : Set ℂ} (h : Controlled C K g) : QCOn K g := by
  obtain ⟨V,A,h⟩ := h
  exact ⟨V,A,C,h⟩

/-- Uniform in the bounded set. Orientation is available at every
anchor, including anchors on smaller filled sets after restriction. -/
structure PlaneQC (H : ℂ ≃ₜ ℂ) : Prop where
  bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ K : Set ℂ, IsBounded K →
    Controlled C K H ∧ Controlled C K H.symm
  direct : ∀ K : Set ℂ, ∀ x ∈ K, DirectAt H K x

theorem PlaneQC.local_bounds (h : PlaneQC H) {K : Set ℂ} (hb : IsBounded K) :
    QCOn K H ∧ QCOn K H.symm := by
  obtain ⟨_,_,hh⟩ := h.bound
  exact ⟨(hh K hb).1.qc,(hh K hb).2.qc⟩

theorem solution_controlled (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) {K : Set ℂ} (hb : IsBounded K) :
    Controlled ((1+(k:ℝ))/(1-k)) K H := by
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  let V : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  refine ⟨V,_,hr,H.continuous.continuousOn,H.injective.injOn,h.weak V,
    h.energy hp isBounded_ball,by positivity,?_⟩
  filter_upwards [ae_restrict_of_ae (h.distortion hk d hp)] with z hz
  exact ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩

theorem plane_of_solution (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) : PlaneQC H := by
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,hq,_,hg⟩ := h.reciprocal d hk hp
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  exact ⟨⟨_,(one_le_div (sub_pos.mpr hk')).mpr (by linarith [k.coe_nonneg]),fun _ hb =>
    ⟨solution_controlled h d hk hp hb,solution_controlled hg hd hk hq.le hb⟩⟩,
    fun _ _ hx => direct_at_of_normalized hx H.continuous H.injective h.infinity⟩

end LeanLibrary.Surgery
