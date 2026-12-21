module

public import LeanLibrary.ComplexDynamics.NegligibleSeams.Inverse

/-! NegligibleSeams — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NegligibleSeams

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

theorem lifted_null (hl : Linear g b a U V) (hM : 0 < M.re) (hs : volume S = 0) :
    ∀ᵐ z : ℂ, ∀ᶠ n in atTop, representative M V n z ∉ S := by
  have hn := hl.inverse.deriv.continuousAt.eventually_ne
    (show deriv V 0 ≠ 0 by rw [hl.normal.deriv];exact one_ne_zero)
  obtain ⟨r,hr⟩ := far_left
    ((hl.inverse.eventually_analyticAt.and hn).filter_mono nhdsWithin_le_nhds)
  filter_upwards [ae_all_iff.mpr (fun n => inverse_null hs (representative M V n))] with z hz
  filter_upwards [retreat_more hM z r] with n hh
  obtain ⟨hu,hv⟩ := hr _ hh
  have he : HasDerivAt (fun w : ℂ => Complex.exp (w-n*M)) (Complex.exp (z-n*M)) z := by
    simpa only [mul_one] using! ((hasDerivAt_id' z).sub_const ((n:ℂ)*M)).cexp
  apply hz n
  · have ha : AnalyticAt ℂ (fun w => w-n*M) z := analyticAt_id.sub analyticAt_const
    exact hu.comp_of_eq ha.cexp rfl
  · have hq : HasDerivAt (representative M V n)
        (deriv V (Complex.exp (z-n*M)) * Complex.exp (z-n*M)) z :=
      HasDerivAt.comp z hu.differentiableAt.hasDerivAt he
    rw [hq.deriv]
    exact mul_ne_zero hv (Complex.exp_ne_zero _)

/-- The countably many physical exceptional times are excluded
simultaneously for all sufficiently late representatives. -/
theorem avoids (hl : Linear g b a U V) (hM : 0 < M.re) (h : ExteriorChart c G) :
    ∀ᵐ z : ℂ, ∀ᶠ n in atTop, ∀ m : ℕ,
      (quadraticMap c)^[m] (representative M V n z) ∉ obstructions G := by
  have hn : volume (⋃ m : ℕ, (quadraticMap c)^[m] ⁻¹' obstructions G) = 0 :=
    measure_iUnion_null fun m => iterates_null (obstructions_null h) c m
  filter_upwards [lifted_null hl hM hn] with z hz
  exact hz.mono fun _ hw m hm => hw (mem_iUnion.mpr ⟨m,hm⟩)

end LeanLibrary.NegligibleSeams
