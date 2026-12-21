module

public import LeanLibrary.ComplexDynamics.ConjugateTraces.Extension
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Maximum
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Real
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Imaginary
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Projection
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Linear

public section
noncomputable section

namespace LeanLibrary.ConjugateTraces

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent
open LeanLibrary.ReflectedParts

theorem conjugate_traces {P Q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ P unitBall)
    (hq : AnalyticOnNhd ℂ Q unitBall) (h : MatchingTraces P Q) :
    ∃ a b : ℂ, ∀ z ∈ unitBall, P z = a ∧ Q z = b := by
  have ho : IsOpen unitBall := isOpen_ball
  have hc : IsConnected unitBall := isConnected_ball (x := (0 : ℂ)) one_pos
  have hd : AnalyticOnNhd ℂ (fun z => P z - Q z) unitBall :=
    fun z hz => (hp z hz).sub (hq z hz)
  have hs : AnalyticOnNhd ℂ (fun z => P z + Q z) unitBall :=
    fun z hz => (hp z hz).add (hq z hz)
  apply constant_pair
  · rcases open_projection hd Complex.isOpenMap_re with k | k
    · exact k
    · have ht := trace_continuous (p := fun z => (P z - Q z).re)
        (Complex.continuous_re.comp_continuousOn hd.continuousOn) (trace_real h)
      exact hd.eq_const_of_re_eq_const (trace_no_open ht k) ho hc
  · rcases open_projection hs Complex.isOpenMap_im with k | k
    · exact k
    · have ht := trace_continuous (p := fun z => (P z + Q z).im)
        (Complex.continuous_im.comp_continuousOn hs.continuousOn) (trace_imag h)
      exact hs.eq_const_of_im_eq_const (trace_no_open ht k) ho hc

end LeanLibrary.ConjugateTraces
