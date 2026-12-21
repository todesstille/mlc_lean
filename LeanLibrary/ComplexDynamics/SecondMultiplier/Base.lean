module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem second_at_one {h : ℂ → ℂ} (hh : h ∈ baseClass) :
    sigma h 1 = 0 ∧ source h 1 = 0 ∧ second h 1 = 1 := by
  -- BEGIN PROOF
  have hmem : (1 : ℂ) ∈ window := mem_ball_self (by norm_num [radius])
  obtain ⟨_, hb, hu⟩ := size hh hmem
  have hsigma : sigma h 1 = 0 := (sigma_zero_iff hb hu).mpr rfl
  have hsource : source h 1 = 0 := by
    simpa only [one_mul, hsigma] using ((sigma_germ (source_data hh hmem) one_ne_zero).2.symm)
  exact ⟨hsigma, hsource, by rw [second_identity hh hmem, hsource, mul_zero, zero_mul, add_zero]⟩
  -- END PROOF

end LeanLibrary.SecondMultiplier
