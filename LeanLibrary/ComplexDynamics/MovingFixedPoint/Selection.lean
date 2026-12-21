module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem select_fixed {H : Family} {L b : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Varies H L U) (ha : a ∈ U)
    (hb : AnalyticAt ℂ b a) (hz : b a = point H L a) (hn : b a ≠ 0)
    (hf : ∀ᶠ t in 𝓝 a, moving H L t (b t) = b t) :
    b =ᶠ[𝓝 a] point H L := by
  -- BEGIN PROOF
  have hmem : b a ∈ localDisk := hz.symm ▸ (size (h.base a ha) (h.range ha)).1
  have hdisk := (show IsOpen localDisk from isOpen_ball).mem_nhds hmem
  filter_upwards [h.domain.mem_nhds ha, hb.continuousAt.preimage_mem_nhds hdisk,
    hb.continuousAt.eventually_ne hn, hf] with t ht htD htne hfix
  obtain ⟨hl, _, hnorm, _⟩ := window_bounds (h.range ht)
  exact other_fixed (h.base t ht) hl hnorm htD htne hfix
  -- END PROOF

end LeanLibrary.MovingFixedPoint
