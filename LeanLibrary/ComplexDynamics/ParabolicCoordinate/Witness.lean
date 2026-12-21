module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem attracting_nonempty {h : ℂ → ℂ} (hh : h ∈ baseClass) (R : ℝ) :
    (attracting h R).Nonempty := by
  -- BEGIN PROOF
  refine ⟨transit h ((R : ℂ) + 1), ?_⟩
  change R < (transit h (transit h ((R : ℂ) + 1))).re
  rw [transit_involution hh, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  linarith
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
