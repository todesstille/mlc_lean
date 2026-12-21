module

public import LeanLibrary.ComplexDynamics.StabilizedBranches.Coordinate

/-! StabilizedBranches — Result. -/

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

structure Sheet (c : ℂ) (p : ℕ) (M : ℂ) (V : ℂ → ℂ) (U : Set ℂ)
    (Y : ℂ → ℂ) (m : ℕ) (B : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ B U
  hit : ∀ w ∈ U, Hits c p M V (B w) m (Y w)

theorem Sheet.injective (h : Sheet c p M V U Y m B) (hy : InjOn Y U) : InjOn B U := by
  intro v hv w hw he
  obtain ⟨n,hv',hw'⟩ := (Filter.Eventually.and (h.hit v hv) (h.hit w hw)).exists
  exact hy hv hw (hv'.symm.trans (he ▸ hw'))

theorem periodic {f : ℂ → ℂ} (hv : Linear (f^[p]) u a κ V) (m n : ℕ) :
    f^[m+n*p] u = f^[m] u := by
  rw [iterate_add_apply,Nat.mul_comm,iterate_mul,(show IsFixedPt (f^[p]) u from
    returns hv).iterate n]

/-- Every single hit lifts the entire target provided the indicated
point on the periodic orbit is omitted. -/
theorem extend (g : Target c U Y) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hy : ∀ w ∈ U, Y w ≠ (quadraticMap c)^[m] u)
    (hz : Hits c p M V z m (Y x)) :
    ∃ B, Sheet c p M V U Y m B ∧ B x = z := by
  obtain ⟨F,hF,he⟩ := system_of_hit g hx hv hm hz
  obtain ⟨K,hK,hs⟩ := hF.coordinate g hx hv hm he
  have ha := log_positive hm hv.expands
  have hl : ∀ w ∈ U, ∀ᶠ n in atTop, V (κ (F n w)) = F n w := by
    intro w hw
    exact (hF.into g hx hv hm he isCompact_singleton (singleton_subset_iff.mpr hw)
      (show {v | V (κ v) = v} ∈ 𝓝 u from hv.regular.left)).mono fun _ hh => hh (mem_singleton w)
  have hn : ∀ w ∈ U, K w ≠ 0 := by
    intro w hw h₀
    obtain ⟨n,h₁,h₂,h₃⟩ := ((hs w hw).and ((hl w hw).and hF.branches)).exists
    have h : a^n * κ (F n w) = 0 := h₁.self_of_nhds.trans h₀
    have hk := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hv.nonzero)
    rw [hk,hv.center] at h₂
    exact hy w hw (by rw [← h₃.equation _ hw,← h₂,periodic hv])
  have he' : Complex.exp z = K x := by
    obtain ⟨n,h₁,h₂,h₃⟩ := ((hs x hx).and (he.and ((exp_left ha z).eventually hv.cancel))).exists
    rw [← show a^n * κ (F n x) = K x from h₁.self_of_nhds,h₂,representative,h₃,Complex.exp_sub,Complex.exp_nat_mul,hm,
      mul_div_cancel₀ _ (pow_ne_zero _ hv.nonzero)]
  obtain ⟨B,hB,hx',hex⟩ := pointed_log g.domain g.simple hK hn hx he'
  refine ⟨B,⟨hB,fun w hw => ?_⟩,hx'⟩
  unfold Hits
  filter_upwards [hs w hw,hl w hw,hF.branches] with n hs' hl' hb
  rw [representative,Complex.exp_sub,Complex.exp_nat_mul,hm,hex w hw,← hs'.self_of_nhds,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hv.nonzero),hl',hb.equation w hw]

end LeanLibrary.StabilizedBranches
