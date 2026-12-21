module

public import LeanLibrary.ComplexDynamics.HornAttraction.Entry

/-! HornAttraction — Critical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

theorem quadratic_germ : deriv (deriv renorm) 0 ≠ 0 := by
  have he := agrees (z := 0) (Or.inl rfl)
  let G := fun z => full z - z
  have ho : analyticOrderAt G 0 = 2 := by
    simpa [G] using one_petal.analyticOrderAt_sub_eq
  have ha : AnalyticAt ℂ G 0 := (full_analytic _ (mem_ball_self one_pos)).fun_sub analyticAt_id
  have hn := (PrimitiveParameter.order_two_jets ha ho).2
  have hh : deriv G =ᶠ[𝓝 0] fun z => deriv renorm z - 1 := by
    filter_upwards [he.eventuallyEq_nhds, projected_open.eventually_mem
      (show (0:ℂ) ∈ projected from Or.inl rfl)] with z hz h
    have hg : G =ᶠ[𝓝 z] fun w => renorm w - w := hz.sub EventuallyEq.rfl
    rw [hg.deriv_eq]
    exact (((projected_analytic _ h).differentiableAt.hasDerivAt.sub (hasDerivAt_id' z))).deriv
  rw [hh.deriv_eq] at hn
  simpa only [deriv_sub_const] using hn

theorem main_petal : ∃ u : ℂ, Nonempty (Petal 1 u) := by
  obtain ⟨_,U,hu,h⟩ := petal_family one_petal
  obtain ⟨u,h'⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  exact ⟨u,(h u h').2⟩

theorem crit_ne_zero (n : ℕ) : full^[n] 1 ≠ 0 := by
  obtain ⟨_,⟨P⟩⟩ := main_petal
  obtain ⟨k,hk⟩ := P.entry
  intro hn
  have hh := P.invariant.iterate n hk
  rw [← iterate_add_apply,add_comm,iterate_add_apply,hn,iterate_zero] at hh
  exact P.zero hh

theorem crit_in_domain (n : ℕ) : full^[n] 1 ∈ projected := by
  apply valid
  simpa only [iterate_succ_apply'] using crit_ne_zero (n+1)

theorem critical_limit : Tendsto (fun n : ℕ => full^[n] 1) atTop (𝓝 0) := by
  obtain ⟨_,⟨P⟩⟩ := main_petal
  obtain ⟨k,hk⟩ := P.entry
  exact (tendsto_add_atTop_iff_nat k).mp (by
    simp only [iterate_add_apply]; exact P.shrink hk)

theorem critical_iterate (n : ℕ) : renorm^[n] 1 = full^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,(agrees (crit_in_domain n)).self_of_nhds]

end LeanLibrary.HornAttraction
