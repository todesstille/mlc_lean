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

theorem trace_real {P Q : ℂ → ℂ} (h : MatchingTraces P Q) :
    ZeroTrace (fun z => (P z - Q z).re) := by
  -- BEGIN PROOF
  intro u hu
  have ha := Complex.continuous_re.continuousAt.tendsto.comp (h u hu)
  simpa only [Function.comp_def, Complex.zero_re, Complex.sub_re, Complex.conj_re] using ha
  -- END PROOF

end LeanLibrary.ConjugateTraces
