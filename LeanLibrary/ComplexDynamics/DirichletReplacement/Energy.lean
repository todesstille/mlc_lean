module

public import LeanLibrary.ComplexDynamics.DirichletReplacement.Area
public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Result
public import LeanLibrary.ComplexDynamics.DbarTransport.Result

/-! DirichletReplacement — Energy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DirichletReplacement

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

def energy (a b : W1p volume Ω 2) :=
  ∫ z in (Ω : Set ℂ), ‖W1p.gradient a z‖^2 + ‖W1p.gradient b z‖^2

theorem positive (a b : W1p volume Ω 2) : 0 ≤ energy a b :=
  integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem estimate (a b : W1p volume Ω 2) :
    MemLp (dbar a b) 2 (volume.restrict (Ω : Set ℂ)) ∧
    (∫ z in (Ω : Set ℂ), ‖dbar a b z‖^2) ≤ energy a b / 2 := by
  have ha := Lp.memLp (W1p.gradient a)
  have hb := Lp.memLp (W1p.gradient b)
  have hd : MemLp (dbar a b) 2 (volume.restrict (Ω : Set ℂ)) :=
    (ha.add (hb.const_mul I)).const_mul ((2:ℂ)⁻¹)
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hj := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  refine ⟨hd,?_⟩
  rw [energy,← integral_div]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((hi.add hj).div_const 2) (fun z => ?_)
  rw [dbar,norm_mul,norm_inv,Complex.norm_ofNat]
  have hh := norm_add_le (W1p.gradient a z) (I*W1p.gradient b z)
  rw [norm_mul,norm_I,one_mul] at hh
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖W1p.gradient a z‖ - ‖W1p.gradient b z‖)]

end LeanLibrary.DirichletReplacement
