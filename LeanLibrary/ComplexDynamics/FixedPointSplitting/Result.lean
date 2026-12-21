module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Window
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Reciprocal
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Source
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Analytic
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Bounds
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Evaluate
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Uniqueness
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Origin
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Coincidence
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Formula
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Simple
public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Two

public section
noncomputable section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

variable {h : ℂ → ℂ} {l : ℂ}

theorem source_data (hh : h ∈ baseClass) (hl : l ∈ window) : SourceData h l := by
  obtain ⟨hn,hb,hu,ht⟩ := window_bounds hl
  obtain ⟨hm,hc,hd⟩ := reciprocal_window hn hb hu ht
  exact make_source hh hn hm hc hd

theorem sigma_analytic (hh : h ∈ baseClass) : AnalyticOnNhd ℂ (sigma h) window :=
  fun _ hl => (sigma_germ (source_data hh hl) (window_bounds hl).1).1

theorem size (hh : h ∈ baseClass) (hl : l ∈ window) :
    sigma h l ∈ localDisk ∧ ‖l-1‖ ≤ 16 * ‖sigma h l‖ ∧ ‖sigma h l‖ ≤ 6 * ‖l-1‖ := by
  obtain ⟨hn,hb,hu,ht⟩ := window_bounds hl
  have hs := source_data hh hl
  exact sigma_bounds hs (sigma_germ hs hn).2 hb hu ht

theorem fixed_set (hh : h ∈ baseClass) (hl : l ∈ window) :
    {z ∈ localDisk | twist h l z = z} = ({0, sigma h l} : Set ℂ) := by
  obtain ⟨hn,_,hu,_⟩ := window_bounds hl
  have hs := source_data hh hl
  exact two_points (origin_fixed hh l).1 (size hh hl).1
    (sigma_fixed hh hn hs (sigma_germ hs hn).2)
    (fun _ hz h0 h => other_fixed hh hn hu hz h0 h)

theorem second_identity (hh : h ∈ baseClass) (hl : l ∈ window) :
    second h l = 1 + l * source h l * deriv (slopeMap h) (source h l) := by
  have hs := source_data hh hl
  have hn := (window_bounds hl).1
  exact second_formula hh hn hs (sigma_germ hs hn).2

theorem simple_pair (hh : h ∈ baseClass) (hl : l ∈ window) (hne : l ≠ 1) :
    sigma h l ≠ 0 ∧ deriv (twist h l) 0 ≠ 1 ∧ deriv (twist h l) (sigma h l) ≠ 1 := by
  obtain ⟨_,hb,hu⟩ := size hh hl
  exact ⟨fun h => hne ((sigma_zero_iff hb hu).mp h),(origin_fixed hh l).2.trans_ne hne,
    second_simple hh (window_bounds hl).1 (source_data hh hl) hne (second_identity hh hl)⟩

end LeanLibrary.FixedPointSplitting
