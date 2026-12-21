module

public import LeanLibrary.ComplexDynamics.LiftDifferentials.Conformal
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! LiftDifferentials — Representatives. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDifferentials

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

/-- Representatives in a sufficiently small linearization disk.
Each step towards the left adds one inverse full return. -/
def representative (M : ℂ) (V : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  V (Complex.exp (z - n*M))

def stays (M : ℂ) (V : ℂ → ℂ) (K : Set ℂ) : Set ℂ :=
  {z | ∀ᶠ n : ℕ in atTop, representative M V n z ∈ K}

theorem back_step (hv : Linear g y b U V) (hm : Complex.exp M = b) :
    ∃ r : ℝ, ∀ (z : ℂ) (n : ℕ), (z-n*M).re < r →
      g (representative M V (n+1) z) = representative M V n z := by
  obtain ⟨r,hr⟩ := far_left (hv.law'.filter_mono nhdsWithin_le_nhds)
  refine ⟨r,fun z n hn => ?_⟩
  have ha := log_positive hm hv.expands
  have he : z-((n+1:ℕ):ℂ)*M = z-n*M-M := by push_cast;ring
  rw [representative,representative,he,hr _ (by rw [sub_re];linarith),
    Complex.exp_sub,hm,mul_div_cancel₀ _ hv.nonzero]

theorem uniform_stays (hv : Linear g y b U V) (hm : Complex.exp M = b) (hk : ∀ z, g z ∈ K ↔ z ∈ K) :
    ∃ r : ℝ, ∀ (z : ℂ) (n : ℕ), (z-n*M).re < r →
      (z ∈ stays M V K ↔ representative M V n z ∈ K) := by
  obtain ⟨r,hr⟩ := back_step hv hm
  have ha := log_positive hm hv.expands
  refine ⟨r,fun z n hn => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨m,hm'⟩ := eventually_atTop.mp hz
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_max_right m n)
    have h : representative M V (n+l) z ∈ K := hm' _ (hl ▸ Nat.le_max_left m n)
    suffices ∀ p : ℕ, representative M V (n+p) z ∈ K → representative M V n z ∈ K from this l h
    intro p
    induction p with
    | zero => exact id
    | succ p ih =>
      intro hp
      apply ih
      rw [← hr z (n+p) (by
        rw [show z-((n+p:ℕ):ℂ)*M = z-n*M-p*M by push_cast;ring]
        simp only [sub_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at hn ⊢
        exact (sub_le_self _ (by positivity)).trans_lt hn)]
      exact (hk _).mpr hp
  · intro hz
    filter_upwards [eventually_ge_atTop n] with m hm'
    induction m,hm' using Nat.le_induction with
    | base => exact hz
    | succ m hm' ih =>
      have he : (z-m*M).re < r := by
        simp at hn ⊢
        linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm' : (n:ℝ) ≤ m) ha.le]
      exact (hk _).mp (by rwa [hr z m he])

end LeanLibrary.LiftDifferentials
