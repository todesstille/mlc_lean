module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem second_simple {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hn : l ≠ 0)
    (hs : SourceData h l) (hl : l ≠ 1)
    (he : second h l = 1 + l * source h l * deriv (slopeMap h) (source h l)) :
    second h l ≠ 1 := by
  -- BEGIN PROOF
  have hsource : source h l ≠ 0 := by
    intro hz
    have hbound := hs.lower
    rw [hz, norm_zero, mul_zero] at hbound
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hl)).not_ge hbound
  have hreg := (slope_inverse hh).regular _ (ball_subset_closedBall hs.range)
  have hprod := mul_ne_zero (mul_ne_zero hn hsource) hreg
  intro heq
  have hsum : 1 + l * source h l * deriv (slopeMap h) (source h l) = 1 + 0 :=
    (he.symm.trans heq).trans (add_zero _).symm
  exact hprod (add_left_cancel hsum)
  -- END PROOF

end LeanLibrary.FixedPointSplitting
