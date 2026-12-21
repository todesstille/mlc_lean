module

public import LeanLibrary.ComplexDynamics.LowerSections.Defs

public section

namespace LeanLibrary.LowerSections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition

theorem middle_value {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) : criticalValue ∈ interior (middleSection P) := by
  -- BEGIN PROOF
  have hc := (P.holomorphic criticalValue P.value).continuousAt
  have hre : ContinuousAt (fun z => (P.coord z).re) criticalValue :=
    Complex.continuous_re.continuousAt.comp hc
  have him : ContinuousAt (fun z => (P.coord z).im) criticalValue :=
    Complex.continuous_im.continuousAt.comp hc
  have hr₁ : (1/2 : ℝ) < (P.coord criticalValue).re := by simp [P.normalize]; norm_num
  have hr₂ : (P.coord criticalValue).re < (3/2 : ℝ) := by simp [P.normalize]; norm_num
  have hi₁ : (-2 : ℝ) < (P.coord criticalValue).im := by simp [P.normalize]
  have hi₂ : (P.coord criticalValue).im < (2 : ℝ) := by simp [P.normalize]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [P.openRegion.mem_nhds P.value, tendsto_const_nhds.eventually_lt hre.tendsto hr₁,
    hre.tendsto.eventually_lt tendsto_const_nhds hr₂, tendsto_const_nhds.eventually_lt him.tendsto hi₁,
    him.tendsto.eventually_lt tendsto_const_nhds hi₂] with z hz h₁ h₂ h₃ h₄
  exact ⟨⟨hz, h₁.le, h₂.le⟩, h₃.le, h₄.le⟩
  -- END PROOF

end LeanLibrary.LowerSections
