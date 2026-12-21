module

public import LeanLibrary.ComplexDynamics.StabilizedBranches.Systems

/-! StabilizedBranches — Collapse. -/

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

theorem geometric {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hr : 1 < r)
    (h : ∀ᶠ i in atTop, r * d (i+1) ≤ d i) : Tendsto d atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hp := zero_lt_one.trans hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ hr)).mul_const (d N)
  rw [zero_mul] at ht
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => hd _) ?_
  intro n
  change d (n+N) ≤ r⁻¹ ^ n * d N
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,le_inv_mul_iff₀ hp, Nat.succ_add]
    exact (hN (n+N) (Nat.le_add_left _ _)).trans ih

theorem System.collapse (h : System c p U Y m F) (ho : IsOpen U) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V)
    (ht : Tendsto (fun n => F n x) atTop (𝓝 u)) : Flat F u x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hv.expands
  have hf := (differentiable_quadraticMap c).iterate p
  have hd := ((hf.analyticAt u).deriv.continuousAt.tendsto.comp
    (ht.comp (tendsto_add_atTop_nat 1))).norm
  rw [multiplier hv hf] at hd
  refine ⟨ht,geometric (fun _ => norm_nonneg _) hr ?_⟩
  filter_upwards [hd.eventually_const_le hr',h.commute,
    (tendsto_add_atTop_nat 1).eventually h.branches] with n hn he hb
  have he' : F n =ᶠ[𝓝 x] ((quadraticMap c)^[p]) ∘ F (n+1) :=
    (ho.eventually_mem hx).mono fun w hw => (he w hw).symm
  have hD := ((hf _).hasDerivAt.comp x (hb.analytic x hx).differentiableAt.hasDerivAt)
  rw [he'.deriv_eq,hD.deriv,norm_mul]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem System.into (h : System c p U Y m F) (g : Target c U Y) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hz : ∀ᶠ n in atTop, F n x = representative M V n z)
    {K W : Set ℂ} (hk : IsCompact K) (hs : K ⊆ U) (hw : W ∈ 𝓝 u) :
    ∀ᶠ n in atTop, MapsTo (F n) K W := by
  have ht := hv.inverse.continuousAt.tendsto.comp (exp_left (log_positive hm hv.expands) z)
  rw [hv.center] at ht
  have hb : Branches U F := h.branches.mono fun _ h' => ⟨h'.analytic, h'.injective g.injective⟩
  exact compact_entry g.domain g.simple.isPathConnected.isConnected.isPreconnected hb hx
    (h.collapse g.domain hx hv (ht.congr' (EventuallyEq.symm hz))) hk hs hw

end LeanLibrary.StabilizedBranches
