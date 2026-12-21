module

public import LeanLibrary.ComplexDynamics.PetalEntry.Defs

public section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

theorem half_gain {w v : ℂ} {s : ℝ} (hb : s ≤ radius) (he : ‖v-w-1‖ ≤ errInf*s) :
    w.re + 1/2 ≤ v.re := by
  -- BEGIN PROOF
  have hn := (neg_le_abs (v - w - 1).re).trans
    ((Complex.abs_re_le_norm (v - w - 1)).trans he)
  have he' : errInf * s ≤ errInf * radius :=
    mul_le_mul_of_nonneg_left hb (by norm_num [errInf])
  have heq : errInf * radius = 1 / 2 := by norm_num [errInf, radius]
  rw [Complex.sub_re, Complex.sub_re, Complex.one_re] at hn
  linarith
  -- END PROOF

end LeanLibrary.PetalEntry
