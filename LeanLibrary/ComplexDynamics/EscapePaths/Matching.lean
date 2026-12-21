module

public import LeanLibrary.ComplexDynamics.EscapePaths.ChartLift

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

local notation "east" => Filter.comap Complex.re atTop
variable {A q X Y L : ℂ → ℂ} {f : ℕ → J → ℂ} {p₀ : J → ℂ} {m : ℕ → ℤ}

/-- Exact return with the same integer on the entire parameter disk.
The disk may be prescribed before the return path or turn count.
The function p₀ is a logarithm of the returning target. -/
theorem Branch.matching (h : Branch F D k g r) (s : Sheet F D) (d : DisksAt F D 1)
    (hu : r+1 ≤ u.im) (hl : Logarithm L r) (he : ∀ z ∈ high r, target (L z) = g z)
    (hh : ∀ n : ℕ, shifted L u n ∈ high 0)
    (hy : ∀ t : ℝ, mark F k (g (u+t)) = Y (shifted L u t))
    (ht : Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v)) (hv : Exit F D k v)
    (hx : RightInverse F D Y X c τ) (ha : LocalLog A v R)
    (hp : Continuous p₀) (h0 : p₀ 0 = u) (hn : ∀ t, target (p₀ t) ∉ D) :
    ∃ (m : ℕ → ℤ) (f : ℕ → J → ℂ),
      Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
      (∀ n, Continuous (f n)) ∧ (∀ n, f n 0 = g (u+n)) ∧
      (∀ n t, f n t ∈ Fiber F D (target (p₀ t)) (k+1)) ∧
      TendstoUniformly f (fun _ => v) atTop ∧
      TendstoUniformlyOn (fun n => uncurry (candidate X A p₀ (m n))) (fun _ => c) atTop
        (univ ×ˢ closedBall v R) ∧
      ∀ᶠ n in atTop, ReturnChart F D v R p₀ (candidate X A p₀ (m n)) ∧
        (∀ t, f n t ∈ closedBall v R) ∧
        ∀ t, mark F k (f n t) = candidate X A p₀ (m n) t (f n t) := by
  have hc : Continuous (target ∘ p₀) :=
    (continuous_iff_continuousAt.mpr fun z => (target_analytic z).continuousAt).comp hp
  have hu' : u ∈ high r := by change r < u.im; linarith
  obtain ⟨f,hf,hf0,hw,hv',_⟩ := h.after_turns s d hu' hv ht hc hn (by simp [h0])
  obtain ⟨m,hm,hM⟩ := ha.turn_number hu hl he ht
  obtain ⟨hc',hl'⟩ := hx.charts ha hp hm
  refine ⟨m,f,hm,hf,hf0,hw,hv',hl',?_⟩
  filter_upwards [hc',hM,ha.far hp hm τ,Metric.tendstoUniformly_iff.mp hv' R ha.pos]
    with n hC hN hτ hR
  have hb (t : J) : f n t ∈ closedBall v R := (dist_comm _ _).trans_le (hR t).le
  refine ⟨hC,hb,hC.match_lift s hn (hf n) hb (hw n) ?_⟩
  have hτ' := hτ 0 _ (hb 0)
  rw [h0,hf0,← hN] at hτ'
  have hy' := hy n
  rw [ofReal_natCast] at hy'
  rw [candidate,h0,hf0,hy',← hN,hx.agree (show shifted L u n ∈ far τ ∩ high 0 from ⟨hτ',hh n⟩)]

end LeanLibrary.EscapePaths
