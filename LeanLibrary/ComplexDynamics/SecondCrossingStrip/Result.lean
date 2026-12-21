module

public import LeanLibrary.ComplexDynamics.SecondCrossingStrip.Strip

/-! SecondCrossingStrip — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondCrossingStrip

open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap LeanLibrary.TunedParentChoice
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SecondPhaseBand
open LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SharpSecondCap LeanLibrary.DynamicalRays
open scoped ComplexConjugate
open LeanLibrary.Tuning.Root LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {q m n p A : ℕ} {u w v z e : ℂ} {B C H ε x σ r t : ℝ}

/-- In particular, any sufficiently remote integer column has a
purely imaginary crossing after translation, at an ultra-low height. -/
theorem column {b : ℝ} {a : ℝ} {R : ℕ} (h : Deep q m A C a z)
    (hh : z.re = b*R) (hb : b = 1 ∨ b = -1) (hc : C ≤ R)
    (hm : R+A+5 ≤ m) (hv : parameterRay v a = point q m e z) :
    ∃ p : ℕ, (p+R = m ∨ p = m+R) ∧
      parameterRay v a = point q p e (z-z.re) ∧ 2^((p+A)*q)*a < 1 := by
  obtain ⟨p,hp,hz⟩ : ∃ p : ℕ, (p+R = m ∨ p = m+R) ∧ z.re = (m:ℝ)-p := by
    rcases hb with rfl|rfl
    · refine ⟨m-R,Or.inl (by omega),?_⟩
      rw [hh,one_mul,Nat.cast_sub (by omega)];ring
    refine ⟨m+R,Or.inr rfl,?_⟩
    rw [hh,Nat.cast_add];ring
  have he : |(p:ℝ)-m| = R := by
    rw [abs_sub_comm,← hz,hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)]
    rcases hb with rfl|rfl <;> simp
  refine ⟨p,hp,hv.trans ?_,h p (by rw [he];exact hc) (by omega)
    (by rw [hz,sub_self,abs_zero];norm_num)⟩
  unfold SecondPhysicalWindow.point
  rw [hz,ofReal_sub,ofReal_natCast,ofReal_natCast]
  rw [show (p:ℂ)-(z-(m-p)) = m-z by ring]

end LeanLibrary.SecondCrossingStrip
