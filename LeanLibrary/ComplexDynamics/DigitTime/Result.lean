module

public import LeanLibrary.ComplexDynamics.DigitTime.Sign
public import LeanLibrary.ComplexDynamics.DigitTime.Cone
public import LeanLibrary.ComplexDynamics.DigitTime.Coefficient
public import LeanLibrary.ComplexDynamics.DigitTime.Reciprocal
public import LeanLibrary.ComplexDynamics.DigitTime.Real
public import LeanLibrary.ComplexDynamics.DigitTime.Index
public import LeanLibrary.ComplexDynamics.DigitTime.Width
public import LeanLibrary.ComplexDynamics.DigitTime.Periodic
public import LeanLibrary.ComplexDynamics.DigitTime.Direct
public import LeanLibrary.ComplexDynamics.DigitTime.Reflected

public section
noncomputable section

namespace LeanLibrary.DigitTime

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition
open LeanLibrary.DigitChart LeanLibrary.SectorReflection LeanLibrary.ReflectedLift
open scoped ComplexConjugate

variable {b g : ℂ → ℂ} {r m K : ℝ} {v : ℂ}

theorem chart_sector (hc : Chart b g m r) (hm : Large r m) (hv : v ∈ ball (0 : ℂ) r) :
    SectorTime m (digit g m v) r := by
  obtain ⟨hq,hm0⟩ := index_positive hm
  have hh := real_orientation m (digit g m v)
  have he := multiply_error hm0 (hc.value v hv)
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at he
  obtain ⟨hn,hc',hl⟩ := positive_sector hq (hh.trans_lt (hc.sector v hv))
  have hr := reciprocal_loss hq hn hl he
  exact ⟨hn,hc',hr,inverse_real hr⟩

theorem chart_clock (hc : Chart b g m r) (hm : Large r m) (hv : v ∈ ball (0 : ℂ) r)
    {W : ℝ} (hw : W = ((oriented m (digit g m v))⁻¹).re - K) :
    |m| - clockLoss r K ≤ W - 3/2 :=
  digit_width (chart_sector hc hm hv) hw

end LeanLibrary.DigitTime
