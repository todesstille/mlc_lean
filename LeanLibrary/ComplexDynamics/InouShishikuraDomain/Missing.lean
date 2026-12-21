module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem excluded_point : (-1 : ℂ) ∉ domainV := by
  -- BEGIN PROOF
  intro hm
  rw [domainV, mem_insert_iff] at hm
  rcases hm with he | ⟨w, hw, hL⟩
  · norm_num at he
  · have hne : 1 + w ≠ 0 := by
      intro he
      rw [add_comm] at he
      have hw' : w = -1 := eq_neg_of_add_eq_zero_left he
      exact hw (hw' ▸ (by norm_num [ellipse] : (-1 : ℂ) ∈ ellipse))
    have hmul : -4 * w = -1 * (1+w)^2 :=
      (div_eq_iff (pow_ne_zero _ hne)).mp hL
    have hs : (w - 1)^2 = 0 := by linear_combination hmul
    have hw' : w = 1 := by
      by_contra hn
      exact pow_ne_zero _ (sub_ne_zero.mpr hn) hs
    exact hw (hw' ▸ (by norm_num [ellipse] : (1 : ℂ) ∈ ellipse))
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
