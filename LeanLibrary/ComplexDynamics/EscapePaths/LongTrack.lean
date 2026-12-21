module

public import LeanLibrary.ComplexDynamics.EscapePaths.TravelZones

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

def stretch (length : ℕ → ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (n : ℕ) (t : J) :=
  Z n (travel (length n) t)

@[simp] theorem stretch_zero : stretch length Z n 0 = Z n 0 := by simp [stretch]
@[simp] theorem stretch_one : stretch length Z n 1 = Z n (length n) := by simp [stretch]

/-- End convergence only on bounded time intervals. In the middle no
rate of contraction or lower bound on the number of turns is used. -/
structure LongTrack (a c : ℂ) (length : ℕ → ℝ) (Z : ℕ → ℝ → ℂ → ℂ)
    (leftEnd rightEnd : ℝ → ℂ) : Prop where
  growing : Tendsto length atTop atTop
  left : Tendsto leftEnd atTop (𝓝 c)
  right : Tendsto rightEnd atTop (𝓝 c)
  first : ∀ B > 0, ∀ ε > 0, ∀ᶠ p in nearby a, ∀ x ∈ Icc 0 B,
    ‖Z p.1 x p.2 - leftEnd x‖ ≤ ε
  last : ∀ B > 0, ∀ ε > 0, ∀ᶠ p in nearby a, ∀ x ∈ Icc 0 B,
    ‖Z p.1 (length p.1-x) p.2 - rightEnd x‖ ≤ ε
  middle : ∀ ε > 0, ∃ B : ℝ, ∀ᶠ p in nearby a, ∀ x ∈ Icc B (length p.1-B),
    ‖Z p.1 x p.2 - c‖ ≤ ε

theorem LongTrack.uniform (h : LongTrack a c length Z leftEnd rightEnd) (he : 0 < ε) :
    ∀ᶠ p in nearby a, ∀ t, ‖stretch length Z p.1 t p.2 - joinedEnds leftEnd rightEnd c t‖ ≤ ε := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h.left _ (half_pos he))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h.right _ (half_pos he))
  obtain ⟨A,hA⟩ := h.middle _ (half_pos he)
  let B := max 1 (max L (max R A))
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hl : L ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hr : R ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha : A ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hl' (x : ℝ) (hx : B ≤ x) : ‖leftEnd x - c‖ ≤ ε/2 := by
    rw [← dist_eq_norm]; exact (hL x (hl.trans hx)).le
  have hr' (x : ℝ) (hx : B ≤ x) : ‖rightEnd x - c‖ ≤ ε/2 := by
    rw [← dist_eq_norm]; exact (hR x (hr.trans hx)).le
  filter_upwards [h.first B hb _ he,h.last B hb _ he,hA,
    tendsto_fst.eventually (h.growing.eventually (eventually_ge_atTop (2*B)))]
    with p hf hg hm hp t
  unfold stretch
  rcases travel_zones hb hp hl' hr' t with ⟨hx,heq⟩|⟨hx,heq⟩|⟨hx,hy,hz⟩
  · rw [heq]; exact hf _ hx
  · rw [heq]; simpa only [sub_sub_cancel] using hg _ hx
  · let x := travel (length p.1) t
    have hu := hm x ⟨ha.trans hx,by dsimp [x]; linarith⟩
    rw [← dist_eq_norm] at hu hz ⊢
    exact (dist_triangle_right _ _ c).trans (by linarith)

end LeanLibrary.EscapePaths
