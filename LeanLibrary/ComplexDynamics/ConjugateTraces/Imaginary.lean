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

theorem trace_imag {P Q : ℂ → ℂ} (h : MatchingTraces P Q) :
    ZeroTrace (fun z => (P z + Q z).im) := by
  -- BEGIN PROOF
  intro u hu
  have ha := Complex.continuous_im.continuousAt.tendsto.comp (h u hu)
  simpa only [Function.comp_def, Complex.zero_im, Complex.sub_im, Complex.conj_im,
    sub_neg_eq_add, Complex.add_im] using ha
  -- END PROOF

end LeanLibrary.ConjugateTraces
