module

public import LeanLibrary.ComplexDynamics.SheetGerms.Agreement

/-! SheetGerms — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.PeriodTiles

theorem turns (j : ℤ) :
    Hits c p M V (z+j*vertical) m y ↔ Hits c p M V z m y := by
  have he (n : ℕ) : representative M V n (z+j*vertical) = representative M V n z := by
    rw [representative,representative,add_sub_right_comm,Complex.exp_add,
      show Complex.exp (j*vertical) = 1 from Complex.exp_int_mul_two_pi_mul_I j,mul_one]
  simp only [Hits,he]

theorem shifts (l : ℕ) :
    Hits c p M V (z+l*M) m y ↔ Hits c p M V z (m+l*p) y := by
  have he (n : ℕ) :
      representative M V (n+l) (z+l*M) = representative M V n z := by
    simp only [representative,Nat.cast_add,add_mul,add_sub_add_right_eq_sub]
  have hi (n : ℕ) : m+(n+l)*p = m+l*p+n*p := by rw [add_mul];omega
  constructor
  · intro h
    have hh := (tendsto_add_atTop_nat l).eventually h
    simpa only [Hits,he,hi] using hh
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨N+l,fun i hi' => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show l ≤ i by omega)
    rw [he,hi]
    exact hN _ (by omega)

theorem reduce (h : Hits c p M V z m y) :
    Hits c p M V (z+(m/p:ℕ)*M) (m%p) y := by
  rw [shifts,Nat.mod_add_div']
  exact h

theorem normalize (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (z : ℂ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (y : ℂ),
      (quadraticMap c)^[m] (representative M V n z) = y →
      ∃ k : ℤ × ℤ, Hits c p M V (z+shift M k) (m%p) y := by
  obtain ⟨r,hr⟩ := finite_test hv hm
  filter_upwards [retreat_more (log_positive hm hv.expands) z r] with n hn m y he
  have hh : Hits c p M V (z-n*M) m y := by
    rw [hr m 0 _ _ (by simpa using hn)]
    simpa [representative] using he
  refine ⟨(((m/p:ℕ):ℤ)- (n:ℤ),0),?_⟩
  rw [show z+shift M (((m/p:ℕ):ℤ)-(n:ℤ),0) = (z-n*M)+(m/p:ℕ)*M by simp only [shift,Int.cast_sub,Int.cast_natCast,Int.cast_zero];ring]
  exact reduce hh

end LeanLibrary.SheetGerms
