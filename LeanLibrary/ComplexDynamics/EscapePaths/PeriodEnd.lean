module

public import LeanLibrary.ComplexDynamics.EscapePaths.PeriodDisk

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

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

/-- Horizontal landing rules out a period without any regularity at
isolated boundary points of the domain. -/
theorem Branch.end_period (h : Branch F D k g r) (s : Sheet F D)
    (hl : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c) (ht : 0 < τ)
    (hp : ∀ z ∈ high r, g (z+τ) = g z) : False := by
  obtain ⟨R,hR,A,M,hA,he⟩ := h.period_disk s ht hp
  have hh (z : ℂ) (hz : z ∈ high R) : z ∈ high r :=
    hR.trans_lt (show R < z.im from hz)
  have h' : Branch F D k g R := ⟨fun _ hz => h.outside _ (hh _ hz),
    fun _ hz => h.hol _ (hh _ hz),fun _ hz => h.sol _ (hh _ hz)⟩
  let u := ↑(max R M + 1) * I
  have hu : u.im = max R M + 1 := by simp [u]
  have hu' : R + 1 ≤ u.im := by rw [hu]; gcongr; exact le_max_left _ _
  have hx (x : ℝ) : u+x ∈ high R := by
    change R < (u+x).im; simp only [add_im,ofReal_im]; linarith
  have hY (x : ℝ) : 1 ≤ (shifted (A ∘ g) u x).im ∧
      (shifted (A ∘ g) u x).im ≤ u.im + M := by
    have H := abs_le.mp ((abs_im_le_norm _).trans (he _ (hx x)).2)
    simp only [shifted,comp_apply,sub_im,add_im,ofReal_im,add_zero]
    constructor <;> linarith [le_max_right R M]
  obtain ⟨Y,hi,hy⟩ := h'.track_hol s hA (fun z hz => (he z hz).1) hu'
    (fun x => zero_lt_one.trans_le (hY x).1)
  obtain ⟨c,hc,hL⟩ := hl Y hi
  have hm : mark F k (g u) ∈ D := (h'.exit (by simpa using hx 0)).before _ (Nat.lt_succ_self _)
  have hd := dist_pos.mpr (show mark F k (g u) ≠ c from fun e => hc (e ▸ hm))
  obtain ⟨T,hT⟩ := hL (u.im+M) _ hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+M-u.re)/τ)
  have hz (m : ℕ) : g (u+↑((m:ℝ)*τ)) = g u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,ofReal_add,← add_assoc,hp _ (hh _ (hx _)),ih]
  let X := (n:ℝ)*τ
  have ha : T ≤ (shifted (A ∘ g) u X).re := by
    have h₁ := (re_le_norm _).trans (he _ (hx X)).2
    rw [shifted,comp_apply,sub_re,add_re,ofReal_re]
    linarith [(div_lt_iff₀ ht).mp hn]
  have H := hT _ ha (hY X).1 (hY X).2
  rw [← hy X,hz n] at H
  exact lt_irrefl _ H

end LeanLibrary.EscapePaths
