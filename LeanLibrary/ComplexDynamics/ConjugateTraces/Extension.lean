module

public import LeanLibrary.ComplexDynamics.ConjugateTraces.Defs

public section

namespace LeanLibrary.ConjugateTraces

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent
open LeanLibrary.ReflectedParts

theorem trace_continuous {p : ℂ → ℝ} (hc : ContinuousOn p unitBall) (h : ZeroTrace p) :
    ContinuousOn (fillTrace p) (closedBall 0 1) := by
  -- BEGIN PROOF
  have hmem : ∀ z : ℂ, z ∈ unitBall ↔ ‖z‖ < 1 := fun z => by
    simp only [unitBall, mem_ball, dist_zero_right]
  have ho : IsOpen unitBall := isOpen_ball
  intro u hu
  by_cases hi : u ∈ unitBall
  · have hnear : ∀ᶠ z in 𝓝 u, z ∈ unitBall := ho.mem_nhds hi
    have he : p =ᶠ[𝓝 u] fillTrace p := hnear.mono fun z hz => by
      simp only [fillTrace, ite_eq_left ((hmem z).mp hz)]
    exact (((hc u hi).continuousAt (ho.mem_nhds hi)).congr he).continuousWithinAt
  have hn : ‖u‖ = 1 := le_antisymm
    (by simpa only [mem_closedBall, dist_zero_right] using hu)
    (le_of_not_gt (fun hl => hi ((hmem u).mpr hl)))
  have hz : fillTrace p u = 0 := by simp [fillTrace, hn]
  have hf : 𝓝 u = 𝓝[unitBall] u ⊔ 𝓝[unitBallᶜ] u := by
    rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ]
  apply ContinuousAt.continuousWithinAt
  change Tendsto (fillTrace p) (𝓝 u) (𝓝 (fillTrace p u))
  rw [hz, hf]
  refine tendsto_sup.mpr ⟨(h u hn).congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin (a := u) (s := unitBall)] with z hz
    simp only [fillTrace, ite_eq_left ((hmem z).mp hz)]
  · filter_upwards [self_mem_nhdsWithin (a := u) (s := unitBallᶜ)] with z hz
    simp only [fillTrace, ite_eq_right (fun hl => hz ((hmem z).mpr hl))]
  -- END PROOF

end LeanLibrary.ConjugateTraces
