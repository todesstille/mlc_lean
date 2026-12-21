module

public import LeanLibrary.ComplexDynamics.CriticalShot.Result

public import LeanLibrary.ComplexDynamics.ExteriorTower.Result

/-! An outgoing reciprocal disk in the physical Fatou strip, using two integer samples. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingStripDisk

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

def center (m : ℕ) := 1+(m:ℂ)
def plane (f U : ℂ → ℂ) := reciprocal f ∘ U

theorem marked (h : Normalized f a B U) (hn : 1+(n:ℝ) ≤ B) :
    U (center n) = orbit f a n := by
  induction n with
  | zero => simpa [center,orbit,post] using h.mark
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hz : center n ∈ band B := by
      change 1 ≤ (center n).re ∧ (center n).re ≤ B
      simp only [center,add_re,one_re,natCast_re]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw : center (n+1) ∈ band B := by
      change 1 ≤ (center (n+1)).re ∧ (center (n+1)).re ≤ B
      simpa only [center,add_re,one_re,natCast_re,Nat.cast_succ,le_add_iff_nonneg_right,
        add_nonneg (Nat.cast_nonneg (α := ℝ) n) zero_le_one,true_and] using hn
    rw [← (h.abel _ hz _ hw).mpr (by simp [center,add_assoc]),ih (by linarith)]
    exact (iterate_succ_apply' _ _ _).symm

theorem injective (hf : f ∈ baseClass) : Injective (reciprocal f) := by
  intro x y he
  exact mul_left_cancel₀ (coeff_ne hf) (inv_injective (neg_injective he))

theorem disk (hf : f ∈ baseClass) (h : Normalized f a B U)
    (hj : 0 < (j:ℝ)) (hm : 8*(j:ℝ) < m) (hb : 1+(m:ℝ)+8*j < B) :
    Disk (plane f U) (center m) (8*j) := by
  have H : ball (center m) (8*(j:ℝ)) ⊆ band B := by
    intro w hw
    have hl := (abs_re_le_norm (w-center m)).trans_lt (mem_ball_iff_norm.mp hw)
    simp only [sub_re,center,add_re,one_re,natCast_re] at hl
    obtain ⟨hl,hr⟩ := abs_lt.mp hl
    exact ⟨show 1 ≤ w.re by linarith, by linarith⟩
  refine ⟨by positivity,?_,injective hf |>.injOn.comp (h.univalent.mono H) (mapsTo_univ ..)⟩
  intro z hz
  have hu := H hz
  exact ((analyticAt_const.fun_mul (h.analytic z hu)).inv
    (mul_ne_zero (coeff_ne hf) (h.avoids hu).1)).neg

end LeanLibrary.OutgoingStripDisk
