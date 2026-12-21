module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Invert
public import LeanLibrary.ComplexDynamics.ReflectedParts.Conjugate
public import LeanLibrary.ComplexDynamics.ReflectedParts.Infinity
public import LeanLibrary.ComplexDynamics.ReflectedParts.Origin
public import LeanLibrary.ComplexDynamics.ReflectedParts.Removable
public import LeanLibrary.ComplexDynamics.ReflectedParts.Boundary
public import LeanLibrary.ComplexDynamics.ReflectedParts.Larger

public section
noncomputable section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem mirrored_analytic {F P N : ℂ → ℂ} {r : ℝ} (h : SplitOn F P N r) :
    AnalyticOnNhd ℂ (mirrorPart N) (ball 0 (1/r)) :=
  mirror_removable (one_div_pos.mpr h.positive) (reflection_continuous h.limit mirror_infinity)
    (fun _ hz ht => reflection_regular hz (inverse_negative h hz ht))

theorem mirror_across {F P N : ℂ → ℂ} {r : ℝ} (h : SplitOn F P N r) :
    AnalyticOnNhd ℂ (mirrorPart N) (closedBall 0 1) :=
  (mirrored_analytic h).mono (reciprocal_above h.positive h.below)

end LeanLibrary.ReflectedParts
