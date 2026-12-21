module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReturnChart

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

variable {P : J → ℂ → ℂ} {b : J → ℂ}

/-- The preimage remains the marked one along the return. Regularity
here follows from the actual exit and is not required on the full disk. -/
theorem ReturnChart.match_lift (h : ReturnChart F D v R p₀ P) (s : Sheet F D)
    (hp : ∀ t, target (p₀ t) ∉ D) (hb : Continuous b)
    (hm : ∀ t, b t ∈ closedBall v R)
    (ht : ∀ t, b t ∈ Fiber F D (target (p₀ t)) (k+1))
    (h0 : mark F k (b 0) = P 0 (b 0)) :
    ∀ t, mark F k (b t) = P t (b t) := by
  let x (t : J) := mark F k (b t)
  let y (t : J) := P t (b t)
  have he (t : J) : Exit F D (k+1) (b t) := ⟨(ht t).1,by rw [(ht t).2]; exact hp _⟩
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (s.analytic (ht t).1 (Nat.le_succ k)).continuousAt.comp (f := b) hb.continuousAt
  have hy : Continuous y :=
    h.joint.comp_continuous (continuous_id.prodMk hb) (fun t => ⟨mem_univ t,hm t⟩)
  let H := D.indicator F
  have hr (t : J) : H (x t) ∈ regular_values := by
    unfold H
    rw [indicator_of_mem (show x t ∈ D from (ht t).1 _ (Nat.lt_succ_self _))]
    exact (he t).regular s (Nat.lt_succ_self _)
  have hh (t : J) : H (x t) = H (y t) := by
    unfold H
    rw [indicator_of_mem (show x t ∈ D from (ht t).1 _ (Nat.lt_succ_self _)),
      indicator_of_mem (show y t ∈ D from h.inside t (hm t))]
    exact mul_left_cancel₀ ((he t).param s) ((ht t).2.trans (h.right t _ (hm t)).symm)
  let U : J → H ⁻¹' regular_values := fun t => ⟨x t,hr t⟩
  let V : J → H ⁻¹' regular_values := fun t => ⟨y t,
    show H (y t) ∈ regular_values from hh t ▸ hr t⟩
  have hU : Continuous U := hx.subtype_mk _
  have hV : Continuous V := hy.subtype_mk _
  have hUV := (s.cover.isCoveringMap_restrictPreimage regular_values).eq_of_comp_eq
    hU hV (funext fun t => Subtype.ext (hh t)) 0 (Subtype.ext h0)
  exact fun t => congrArg Subtype.val (congrFun hUV t)

end LeanLibrary.EscapePaths
