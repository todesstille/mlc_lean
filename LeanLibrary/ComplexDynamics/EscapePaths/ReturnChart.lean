module

public import LeanLibrary.ComplexDynamics.EscapePaths.TurnNumber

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

def candidate (X A : ℂ → ℂ) (p₀ : J → ℂ) (j : ℤ) (t : J) (w : ℂ) :=
  X (p₀ t + j - A w)

/-- Equation (10), as a family of candidate preimages defined on a
single disk throughout the path. -/
structure ReturnChart (F : ℂ → ℂ) (D : Set ℂ) (v : ℂ) (R : ℝ)
    (p₀ : J → ℂ) (P : J → ℂ → ℂ) : Prop where
  hol : ∀ t, AnalyticOnNhd ℂ (P t) (closedBall v R)
  joint : ContinuousOn (uncurry P) (univ ×ˢ closedBall v R)
  inside : ∀ t, MapsTo (P t) (closedBall v R) D
  right : ∀ t, ∀ w ∈ closedBall v R, w * F (P t w) = target (p₀ t)

theorem RightInverse.charts (h : RightInverse F D Y X c r)
    (ha : LocalLog A v R) (hp : Continuous p₀)
    (hm : Tendsto (fun n => (m n : ℝ)) atTop atTop) :
    (∀ᶠ n in atTop, ReturnChart F D v R p₀ (candidate X A p₀ (m n))) ∧
    TendstoUniformlyOn (fun n => uncurry (candidate X A p₀ (m n))) (fun _ => c) atTop
      (univ ×ˢ closedBall v R) := by
  constructor
  · filter_upwards [ha.far hp hm r] with n hn
    constructor
    · intro t w hw
      exact (h.hol _ (hn t w hw)).comp (f := fun z => p₀ t + m n - A z)
        (analyticAt_const.sub (ha.hol w hw))
    · have hc : ContinuousOn (fun z : J × ℂ => p₀ z.1 + m n - A z.2)
          (univ ×ˢ closedBall v R) :=
        ((hp.comp continuous_fst).add continuous_const).continuousOn.sub
          (ha.hol.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2))
      exact h.hol.continuousOn.comp hc (fun z hz => hn _ _ hz.2)
    · exact fun t w hw => h.inside (hn t w hw)
    · intro t w hw
      have hw0 : w ≠ 0 := (ha.right w hw) ▸ (show target (A w) ≠ 0 from Complex.exp_ne_zero _)
      unfold candidate
      rw [h.right _ (hn t _ hw),target_div,target_shift,ha.right _ hw,
        mul_div_cancel₀ _ hw0]
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨B,hB⟩ := east_bound (Metric.tendsto_nhds.mp h.limit ε he)
    filter_upwards [ha.far hp hm B] with n hn z hz
    rw [dist_comm]; exact hB _ (hn _ _ hz.2)

end LeanLibrary.EscapePaths
