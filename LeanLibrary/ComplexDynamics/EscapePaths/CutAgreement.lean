module

public import LeanLibrary.ComplexDynamics.EscapePaths.CutLift

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

theorem Sheet.agree_on_path {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {l x y : T → ℂ} {t₀ : T} (s : Sheet F D) (hx : Continuous x) (hy : Continuous y)
    (dx : ∀ t, x t ∈ D) (dy : ∀ t, y t ∈ D) (hl : ∀ t, l t ∈ regular_values)
    (ex : ∀ t, F (x t) = l t) (ey : ∀ t, F (y t) = l t) (ha : x t₀ = y t₀) :
    x = y := by
  let A := D.indicator F
  have h₁ (t : T) : A (x t) = l t := (indicator_of_mem (dx t) F).trans (ex t)
  have h₂ (t : T) : A (y t) = l t := (indicator_of_mem (dy t) F).trans (ey t)
  have hX (t : T) : x t ∈ A ⁻¹' regular_values :=
    show A (x t) ∈ regular_values from (h₁ t).symm ▸ hl t
  have hY (t : T) : y t ∈ A ⁻¹' regular_values :=
    show A (y t) ∈ regular_values from (h₂ t).symm ▸ hl t
  have H := (s.cover.isCoveringMap_restrictPreimage regular_values).eq_of_comp_eq
    (hx.subtype_mk hX) (hy.subtype_mk hY)
    (funext fun t => Subtype.ext ((h₁ t).trans (h₂ t).symm)) t₀ (Subtype.ext ha)
  exact funext fun t => congrArg Subtype.val (congrFun H t)

theorem OverCut.horizontal (h : OverCut F D K u g) (s : Sheet F D)
    (i : Inverse F D Y) (hu : u ∈ EscapePaths.high 0)
    (hs : ∀ t : ℝ, target (u+t) ∉ closure K) (he : g u = Y u) (n : ℕ) :
    g (u+n) = Y (u+n) := by
  have hc : Continuous (fun t : ℝ => u+t) := continuous_const.add continuous_ofReal
  have hm (t : ℝ) : u+t ∈ EscapePaths.high 0 := by simpa [EscapePaths.high] using hu
  have hh := s.agree_on_path (h.cont.comp_continuous hc (outer_horizontal hs))
    (i.hol.continuousOn.comp_continuous hc hm)
    (fun t => h.inside (outer_horizontal hs t)) (fun t => i.inside (hm t))
    (fun t => regular_target (hm t)) (fun t => h.right _ (outer_horizontal hs t))
    (fun t => i.right _ (hm t)) (t₀ := 0) (by simp [he])
  simpa using congrFun hh n

theorem OverCut.returning (h : OverCut F D K (q 0) g) (s : Sheet F D) (d : Cut K)
    (i : Inverse F D Y) (x : RightInverse F D Y X c r)
    (hq : Continuous q) (hu : q 0 ∈ EscapePaths.high 0)
    (hs : ∀ t : ℝ, target (q 0+t) ∉ closure K) (hn : ∀ t, target (q t) ∉ closure K)
    (he : g (q 0) = Y (q 0)) :
    ∀ᶠ n : ℕ in atTop, g (q 1+n) = X (q 1+n) := by
  obtain ⟨B,hB⟩ := (isCompact_range hq).isBounded.exists_norm_le
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (r+B))] with n hn'
  have hc : Continuous (fun t => q t + n) := hq.add continuous_const
  have hm := outer_reach hc (fun t => by rw [target_nat]; exact hn t)
    (u := q 0) (t := 0) (by simpa using outer_horizontal hs n)
  have hf (t : J) : q t + n ∈ far r := by
    change r < (q t+n).re
    rw [add_re,natCast_re]
    linarith [(abs_le.mp (abs_re_le_norm (q t))).1,hB _ (mem_range_self t)]
  have hi : q 0 + n ∈ EscapePaths.high 0 := by simpa [EscapePaths.high] using hu
  have hh := s.agree_on_path (h.cont.comp_continuous hc hm)
    (x.hol.continuousOn.comp_continuous hc hf) (fun t => h.inside (hm t))
    (fun t => x.inside (hf t)) (fun t => d.regular (outer_avoids (hm t)))
    (fun t => h.right _ (hm t)) (fun t => x.right _ (hf t)) (t₀ := 0)
    ((h.horizontal s i hu hs he n).trans (x.agree ⟨hf 0,hi⟩).symm)
  exact congrFun hh 1

end LeanLibrary.EscapePaths
