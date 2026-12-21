module

public import LeanLibrary.ComplexDynamics.OrientedGerms.Result

/-! Part I §6. Extending an oriented logarithm to the entire plane by two periods. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodExtension

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

open LeanLibrary.OrientedGerms
variable {M L W d : ℂ} {F G : ℂ → ℂ}

/-- The order of the two periods is kept throughout. -/
def vertical : ℂ := 2 * (Real.pi:ℂ) * I

theorem vertical_re : vertical.re = 0 := by simp [vertical]

structure Deck (F : ℂ → ℂ) (M L : ℂ) : Prop where
  cont : Continuous F
  across : ∀ z, F (z+M) = F z + L
  along : ∀ z, F (z+vertical) = F z + vertical

theorem retreat (hM : 0 < M.re) (z : ℂ) (r : ℝ) :
    ∃ n : ℕ, (z-n*M).re < r := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((z.re-r)/M.re)
  have he := (div_lt_iff₀ hM).mp hn
  exact ⟨n,by simp;linarith⟩

theorem retreat_more (hM : 0 < M.re) (z : ℂ) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, (z-n*M).re < r := by
  obtain ⟨m,hm⟩ := retreat hM z r
  filter_upwards [eventually_ge_atTop m] with n hn
  simp at hm ⊢
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (m:ℝ) ≤ n) hM.le]

theorem tails (hM : 0 < M.re) (he : ∀ z : ℂ, z.re < r → F (z+M) = F z+L)
    (hz : z.re < r) (n : ℕ) :
    F (z-n*M)+n*L = F z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (z-((n+1:ℕ):ℂ)*M).re < r := by
      simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hh := he _ ht
    rw [show z-((n+1:ℕ):ℂ)*M + M = z-n*M by push_cast;ring] at hh
    rw [hh] at ih
    rw [← ih]
    push_cast
    ring

theorem coherent (hM : 0 < M.re) (he : ∀ z : ℂ, z.re < r → F (z+M) = F z+L)
    (hz : (z-n*M).re < r) :
    ∀ᶠ k : ℕ in atTop, F (z-k*M)+k*L = F (z-n*M)+n*L := by
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hh := tails hM he hz m
  rw [show z-((n+m:ℕ):ℂ)*M = z-n*M-m*M by push_cast;ring]
  rw [← hh]
  push_cast
  ring

end LeanLibrary.PeriodExtension
