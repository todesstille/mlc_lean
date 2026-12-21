module

public import LeanLibrary.ComplexDynamics.StabilizedBranches.Collapse

/-! StabilizedBranches — Coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StabilizedBranches

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

/-- Simultaneous stabilization on one neighborhood allows the pointwise
eventual values to be glued into an analytic function. -/
theorem stabilize (h : ∀ x ∈ U, ∃ K ∈ 𝓝 x, K ⊆ U ∧
    ∀ᶠ n in atTop, AnalyticAt ℂ (F n) x ∧ EqOn (F n) (F (n+1)) K) :
    ∃ B, AnalyticOnNhd ℂ B U ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, F n =ᶠ[𝓝 w] B := by
  have hh : ∀ x ∈ U, ∃ K ∈ 𝓝 x, K ⊆ U ∧ ∃ N, AnalyticAt ℂ (F N) x ∧
      ∀ n ≥ N, EqOn (F N) (F n) K := by
    intro x hx
    obtain ⟨K,hK,hs,hh⟩ := h x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    refine ⟨K,hK,hs,N,(hN N le_rfl).1,fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hn ih => exact ih.trans (hN n hn).2
  have he : ∀ x, ∃ y, x ∈ U → ∀ᶠ n in atTop, F n x = y := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨K,hK,_,N,_,hN⟩ := hh x hx
      exact ⟨F N x,fun _ => eventually_atTop.mpr
        ⟨N,fun n hn => (hN n hn (mem_of_mem_nhds hK)).symm⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose B hB using he
  have hg : ∀ x ∈ U, AnalyticAt ℂ B x ∧ ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] B := by
    intro x hx
    obtain ⟨K,hK,hs,N,ha,hN⟩ := hh x hx
    have hg : F N =ᶠ[𝓝 x] B := by
      filter_upwards [hK] with w hw
      obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hB w (hs hw))).exists
      exact (hN n hn hw).trans he
    exact ⟨ha.congr hg,eventually_atTop.mpr ⟨N,fun n hn =>
      (EventuallyEq.symm ((eventually_mem_set.mpr hK).mono fun _ hw => hN n hn hw)).trans hg⟩⟩
  exact ⟨B,fun x hx => (hg x hx).1,fun x hx => (hg x hx).2⟩

theorem System.coordinate (h : System c p U Y m F) (g : Target c U Y) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hz : ∀ᶠ n in atTop, F n x = representative M V n z) :
    ∃ B, AnalyticOnNhd ℂ B U ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, (fun v => a^n * κ (F n v)) =ᶠ[𝓝 w] B := by
  apply stabilize (F := fun n v => a^n * κ (F n v))
  intro w hw
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (g.domain.mem_nhds hw)
  have he := h.into g hx hv hm hz (isCompact_closedBall _ _) hs
    (show {v | AnalyticAt ℂ κ v ∧ κ ((quadraticMap c)^[p] v) = a * κ v} ∈ 𝓝 u from
      hv.regular.analytic.eventually_analyticAt.and hv.law)
  refine ⟨_,closedBall_mem_nhds w hr,hs,?_⟩
  filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he,h.commute,h.branches]
    with n hn hn' hd hb
  refine ⟨analyticAt_const.mul ((hn (mem_closedBall_self hr.le)).1.comp
    (hb.analytic _ hw)),fun v hv' => ?_⟩
  dsimp only
  have he' : κ ((quadraticMap c)^[p] (F (n+1) v)) = a * κ (F (n+1) v) := (hn' hv').2
  rw [hd v (hs hv')] at he'
  rw [he',pow_succ,mul_assoc]

end LeanLibrary.StabilizedBranches
