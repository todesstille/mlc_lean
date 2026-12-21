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

theorem trace_no_open {p : ℂ → ℝ} (hc : ContinuousOn (fillTrace p) (closedBall 0 1))
    (ho : IsOpen (p '' unitBall)) (z : ℂ) (hz : z ∈ unitBall) : p z = 0 := by
  -- BEGIN PROOF
  by_contra hn
  have hclosed : unitBall ⊆ closedBall (0 : ℂ) 1 := ball_subset_closedBall
  have hfill : ∀ a ∈ unitBall, fillTrace p a = p a := by
    intro a ha
    simp [fillTrace, mem_ball_zero_iff.mp ha]
  have hf : ContinuousOn (fun a => |fillTrace p a|) (closedBall 0 1) :=
    continuous_abs.comp_continuousOn hc
  obtain ⟨w, hw, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨z, hclosed hz⟩ hf
  have hzpos : 0 < |fillTrace p z| := by
    rw [hfill z hz]
    exact abs_pos.mpr hn
  have hwpos := hzpos.trans_le (isMaxOn_iff.mp hmax z (hclosed hz))
  have hwU : w ∈ unitBall := by
    apply mem_ball_zero_iff.mpr
    by_contra hw'
    simpa [fillTrace, hw'] using hwpos
  have hup : ∀ a ∈ unitBall, |p a| ≤ |p w| := by
    intro a ha
    have hle : |fillTrace p a| ≤ |fillTrace p w| := isMaxOn_iff.mp hmax a (hclosed ha)
    rwa [hfill a ha, hfill w hwU] at hle
  have hnhood := ho.mem_nhds (mem_image_of_mem p hwU)
  by_cases hp : 0 ≤ p w
  · obtain ⟨_, ⟨a, ha, rfl⟩, hgt⟩ := nonempty_nhds_inter_Ioi hnhood (not_isMax (p w))
    have hlt : p w < p a := hgt
    have habs : |p w| < |p a| := by
      rwa [abs_of_nonneg hp, abs_of_nonneg (hp.trans hlt.le)]
    exact (not_lt_of_ge (hup a ha)) habs
  · obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := nonempty_nhds_inter_Iio hnhood (not_isMin (p w))
    have hlt' : p a < p w := hlt
    have hneg : p w < 0 := lt_of_not_ge hp
    have habs : |p w| < |p a| := by
      rw [abs_of_neg hneg, abs_of_neg (hlt'.trans hneg)]
      exact neg_lt_neg hlt'
    exact (not_lt_of_ge (hup a ha)) habs
  -- END PROOF

end LeanLibrary.ConjugateTraces
