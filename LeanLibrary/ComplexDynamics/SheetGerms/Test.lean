module

public import LeanLibrary.ComplexDynamics.StabilizedBranches.Result

/-! Local rigidity of sheets and the choice of the time residue. -/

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

/-- In a far left half-plane the eventual hit equation is already
equivalent to a single finite equation. -/
theorem finite_test (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a) :
    ∃ r : ℝ, ∀ (m n : ℕ) (z y : ℂ), (z-n*M).re < r →
      (Hits c p M V z m y ↔ (quadraticMap c)^[m+n*p] (representative M V n z) = y) := by
  obtain ⟨r,hr⟩ := back_step hv hm
  have ha := log_positive hm hv.expands
  refine ⟨r,fun m n z y hn => ?_⟩
  have hh : ∀ l ≥ n, (quadraticMap c)^[m+l*p] (representative M V l z) =
      (quadraticMap c)^[m+n*p] (representative M V n z) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      rw [Nat.succ_mul,← add_assoc,iterate_add_apply,hr z l (by
        simp only [sub_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at hn ⊢
        exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hl) ha.le) _) hn),ih]
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := ((eventually_ge_atTop n).and h).exists
    exact (hh l hl).symm.trans he
  · intro h
    exact (eventually_ge_atTop n).mono fun l hl => (hh l hl).trans h

theorem representative_regular {f : ℂ → ℂ} (hv : Linear f u a κ V)
    (hm : Complex.exp M = a) (z : ℂ) :
    ∀ᶠ n in atTop, ContinuousAt (representative M V n) z ∧
      ∃ W ∈ 𝓝 z, InjOn (representative M V n) W := by
  obtain ⟨W,hw,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hv.inverse).mpr
    (by rw [hv.normal.deriv]; exact one_ne_zero)
  have he := exp_left (log_positive hm hv.expands) z
  filter_upwards [he.eventually (eventually_mem_set.mpr (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hw))),
    he.eventually hv.inverse.eventually_analyticAt] with n hn ha
  have ht : ContinuousAt (fun z : ℂ => Complex.exp (z-n*M)) z := by fun_prop
  refine ⟨ha.continuousAt.comp (f := fun z : ℂ => Complex.exp (z-n*M)) ht,?_⟩
  obtain ⟨S,hs,hj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (Complex.differentiable_exp.analyticAt (z-n*M))).mpr (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)
  have ht' : ContinuousAt (fun z : ℂ => z-n*M) z := by fun_prop
  refine ⟨_,inter_mem (ht.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hn)) (ht'.preimage_mem_nhds hs),?_⟩
  intro x hx y hy he
  exact sub_left_inj.mp (hj hx.2 hy.2 (hi hx.1 hy.1 he))

end LeanLibrary.SheetGerms
