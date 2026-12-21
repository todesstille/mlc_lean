module

public import LeanLibrary.ComplexDynamics.EscapePaths.Matching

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

/-- The outgoing branch and the returning lifts of a shortened exit.
The limiting parameter w, boundary point c, and both inverse branches
are fixed before choosing any logarithm disk or any return path. -/
structure Transfer (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (u v w c : ℂ)
    (g Y X : ℂ → ℂ) (r τ : ℝ) : Prop where
  high : r+1 ≤ u.im
  branch : Branch F D k g r
  initial : g u = v
  univalent : InjOn g (EscapePaths.high r)
  horizontal : Tendsto (fun x : ℝ => g (u+x)) atTop (𝓝 w)
  outside : c ∉ D
  short : w ∈ Fiber F D c k
  simple : deriv (mark F k) w ≠ 0
  inverse : Inverse F D Y
  extension : RightInverse F D Y X c τ
  returnPath : ∀ {A R p₀}, LocalLog A w R → Continuous (p₀ : J → ℂ) → p₀ 0 = u →
    (∀ t, target (p₀ t) ∉ D) →
    ∃ (m : ℕ → ℤ) (f : ℕ → J → ℂ),
      Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
      (∀ n, Continuous (f n)) ∧ (∀ n, f n 0 = g (u+n)) ∧
      (∀ n t, f n t ∈ Fiber F D (target (p₀ t)) (k+1)) ∧
      TendstoUniformly f (fun _ => w) atTop ∧
      TendstoUniformlyOn (fun n => uncurry (candidate X A p₀ (m n))) (fun _ => c) atTop
        (univ ×ˢ closedBall w R) ∧
      ∀ᶠ n in atTop, ReturnChart F D w R p₀ (candidate X A p₀ (m n)) ∧
        (∀ t, f n t ∈ closedBall w R) ∧
        ∀ t, mark F k (f n t) = candidate X A p₀ (m n) t (f n t)

/-- Return at arbitrary finite depth, including k = 0. -/
theorem Sheet.transfer_of_inj (s : Sheet F D) (d : DisksAt F D 1) (hi : ∀ {r : ℝ} {k : ℕ} {g : ℂ → ℂ}, Branch F D k g r → InjOn g (high r))
    (hland : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c)
    (hext : ∀ {Y c}, Inverse F D Y → Lands Y c → ∃ X τ, RightInverse F D Y X c τ) :
    ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im → v ∈ Fiber F D (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer F D k u v w c g Y X r τ := by
  obtain ⟨r,hr⟩ := s.threshold
  obtain ⟨B,_,hB⟩ := s.log_bound
  obtain ⟨H,hH,h⟩ := s.shorten_uniform_of_inj d hi hland r
  refine ⟨max H (B+1),?_⟩
  intro k u v hu hv
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  have hh := hH.trans hu₁
  obtain ⟨g,hg,h0⟩ := s.branch d hr (show u ∈ high r from show r < u.im by linarith) hv
  obtain ⟨L,Y,c,w,hl,he,hY,hy,hc,hX,ht,hw,hs⟩ := h hg u hu₁
  obtain ⟨X,τ,hx⟩ := hext hY hy
  have hw' : Exit F D k w := ⟨hw.1,by rw [hw.2]; exact hc⟩
  exact ⟨w,c,g,Y,X,r,τ,hh,hg,h0,hi hg,ht,hc,hw,hs,hY,hx,
    fun ha hp => hg.matching s d hh hl he (hg.high_shift he hB hh (by linarith))
      hX ht hw' hx ha hp⟩

theorem Sheet.transfer (s : Sheet F D) (d : DisksAt F D 1) (hd : NoPuncture D)
    (hland : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c)
    (hext : ∀ {Y c}, Inverse F D Y → Lands Y c → ∃ X τ, RightInverse F D Y X c τ) :
    ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im → v ∈ Fiber F D (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer F D k u v w c g Y X r τ :=
  s.transfer_of_inj d (fun h => h.univalent s hd) hland hext

/-- Equations (9) and (10) for the actual reflected quadratic horn,
with no additional dynamical or boundary regularity hypotheses. -/
theorem first_transfer :
    ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im →
      v ∈ Fiber lower lowerDomain (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer lower lowerDomain k u v w c g Y X r τ :=
  lower_sheet.transfer lower_disks lower_no_puncture (fun _ => first_lands) first_extension

end LeanLibrary.EscapePaths
