module

public import LeanLibrary.ComplexDynamics.DiskTrace.Trace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-! DiskTrace — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DiskTrace

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
variable {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

/-- The trace recovers the classical restriction on continuous data,
with arc length as the boundary measure. -/
theorem continuous_trace (hp : p ≠ ∞) (hr : 0 < r)
    {u : W1p volume (disk x r) p} {f : ℂ → ℝ}
    (hf : ContinuousOn f (closedBall x r))
    (hu : W1p.value u =ᵐ[volume.restrict (ball x r)] f) :
    boundary hp x hr u =ᵐ[(μHE[1] : Measure Plane).restrict (sphere (axes x) r)]
      (f ∘ axes.symm) := by
  have hm : MapsTo axes.symm (patch x r) (disk x r) := by
    intro w hw
    exact (show w ∈ axes.symm ⁻¹' (disk x r : Set ℂ) by rwa [← pullback])
  have ht : MeasurePreserving axes.symm volume volume := Complex.equivRealProdL2.symm.measurePreserving
  have he := (W1p.value_compAffineIsometryEquivL_ae axes.symm (pullback x r) u).trans
    ((ht.quasiMeasurePreserving.restrict hm).ae hu)
  have hc : ContinuousOn (f ∘ axes.symm) (closure (patch x r : Set Plane)) := by
    apply hf.comp axes.symm.continuous.continuousOn
    intro z hz
    change z ∈ closure (ball (axes x) r) at hz
    rw [closure_ball _ hr.ne',mem_closedBall] at hz
    rw [mem_closedBall,← axes.isometry.dist_eq,axes.apply_symm_apply]
    exact hz
  have hh := W1p.frontierTrace_ae_eq_of_continuousOn hp (lipschitz x hr) (bounded x r) hc he
  have hm' : (μHE[1] : Measure Plane).restrict (sphere (axes x) r) =
      (μHE[Module.finrank ℝ ℝ] : Measure Plane).restrict (frontier (patch x r : Set Plane)) := by
    rw [Module.finrank_self,show frontier (patch x r : Set Plane) = sphere (axes x) r from
      frontier_ball _ hr.ne']
  rw [hm']
  exact hh

theorem same_approximation (hp : p ≠ ∞) (hr : 0 < r)
    {u v : W1p volume (disk x r) p} (ht : boundary hp x hr u = boundary hp x hr v) :
    ∃ φ : ℕ → TestFunction (disk x r) ℝ ⊤,
      Tendsto (fun n => W1p.ofTestFunctionₗ volume (disk x r) p (φ n)) atTop (𝓝 (u-v)) := by
  obtain ⟨φ,h,_⟩ := approximate ((same_iff hp hr u v).mp ht)
  exact ⟨φ,h⟩

end LeanLibrary.DiskTrace
