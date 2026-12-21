module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Implicit
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Compose
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Selection
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Coincidence
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Continuity
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Removable
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Derivative
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Fixed
public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Constant

public section
noncomputable section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

variable {H : Family} {L : ℂ → ℂ} {U : Set ℂ} {a d : ℂ}

theorem point_regular (h : Varies H L U) (ha : a ∈ U) (hl : L a ≠ 1) :
    AnalyticAt ℂ (point H L) a := by
  obtain ⟨hn,_,hd⟩ := simple_pair (h.base a ha) (h.range ha) hl
  obtain ⟨b,hb,hb0,hf⟩ := local_fixed (g := moving H L) (moving_joint h ha)
    (point_fixed h ha) hd
  exact hb.congr (select_fixed h ha hb hb0 (hb0.trans_ne hn) hf)

theorem point_analytic (h : Varies H L U) : AnalyticOnNhd ℂ (point H L) U := by
  intro t ht
  by_cases he : L t = 1
  · refine remove_collision (h.parameter t ht) ?_
      (continuous_collision h ht he ((point_zero h ht).mpr he)) ?_
    · filter_upwards [h.domain.mem_nhds ht] with u hu
      exact (point_zero h hu).mpr
    · filter_upwards [h.domain.mem_nhds ht] with u hu
      exact point_regular h hu
  · exact point_regular h ht he

theorem mult_analytic (h : Varies H L U) : AnalyticOnNhd ℂ (mult H L) U :=
  fun _ ha => along_graph (g := moving H L) (moving_joint h ha) (point_analytic h _ ha)

theorem mult_jet (h : Varies H L U) (ha : a ∈ U) (hl : L a = 1) (hd : HasDerivAt L d a) :
    mult H L a = 1 ∧ HasDerivAt (mult H L) (-d) a := by
  constructor
  · rw [mult,hl]
    exact (second_at_one (h.base a ha)).2.2
  · exact derivative_along (H := H) hd hl
      ((h.domain.eventually_mem ha).mono (fun u hu => h.base u hu))

end LeanLibrary.MovingFixedPoint
