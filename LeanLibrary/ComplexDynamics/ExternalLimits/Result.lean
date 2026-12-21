module

public import LeanLibrary.ComplexDynamics.ExternalLimits.Select
public import LeanLibrary.ComplexDynamics.ExternalLimits.Origin
public import LeanLibrary.ComplexDynamics.ExternalLimits.Moving
public import LeanLibrary.ComplexDynamics.ExternalLimits.Confine
public import LeanLibrary.ComplexDynamics.ExternalLimits.Image
public import LeanLibrary.ComplexDynamics.ExternalLimits.Limit

public section
noncomputable section

namespace LeanLibrary.ExternalLimits

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster

variable {g H L : ℂ → ℂ} {a b : ℕ → ℂ} {c w x y : ℂ} {T : ℝ}

theorem limits_with_shift (h : ExternalSeries c g) (ha : Approach a)
    (hw : w ∈ rightPlane) (hb : Tendsto b atTop (𝓝 w))
    (hx : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => rescale g (a n) (b n)) atTop (𝓝 y)) : x = y := by
  obtain ⟨s,f,hf⟩ := cluster_exists h ha right_properties.1
  exact (cluster_at_one hf hx).symm.trans (cluster_at_shift h ha hf hw hb hy)

theorem limits_in_compact (h : ExternalSeries c g) (ha : Approach a)
    (hb : containedShifts b)
    (hx : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => rescale g (a n) (b n)) atTop (𝓝 y)) : x = y := by
  obtain ⟨w,hw,s,hs,hl⟩ := shift_subsequence hb
  exact limits_with_shift h (approach_subseq ha hs) hw hl
    (hx.comp hs.tendsto_atTop) (hy.comp hs.tendsto_atTop)

theorem fixed_of_approach (h : ExteriorChart c g) (hj : CollarMap T (transport g H))
    (hd : Doubling T (transport g H) L) (ha : Approach a)
    (ho : ∀ᶠ n in atTop, H (externalPoint g (a n)) ∈ outside c)
    (hx : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x))
    (hh : ContinuousAt H x) : H x = x :=
  (limits_in_compact h.toExternalSeries ha (shifts_of_approach hj hd ha) hx
    (shifted_limit (shifted_values h hj hd ha ho) hx hh)).symm

end LeanLibrary.ExternalLimits
