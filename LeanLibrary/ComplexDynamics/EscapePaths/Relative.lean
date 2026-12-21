module

public import LeanLibrary.ComplexDynamics.EscapePaths.RealHistory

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

/-- Local univalence on common disks, with one common omitted value.
The maps need neither a common bound nor a global inverse. -/
def CommonDisks (gₙ : ℕ → ℂ → ℂ) (Ω : Set ℂ) (c : ℂ) :=
  ∀ z ∈ Ω, ∃ r > 0, ∀ n : ℕ, Disk (gₙ n) z r ∧ ∀ u ∈ ball z r, gₙ n u ≠ c

def Relative (gₙ : ℕ → ℂ → ℂ) (c x y : ℂ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n, dist (gₙ n y) c ≤ A * dist (gₙ n x) c

theorem Relative.trans (h : Relative gₙ c u v) (h' : Relative gₙ c v w) :
    Relative gₙ c u w := by
  obtain ⟨A,hA,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := h'
  exact ⟨B*A,mul_nonneg hB hA,fun n => by
    rw [mul_assoc]; exact (h₂ n).trans (mul_le_mul_of_nonneg_left (h₁ n) hB)⟩

theorem CommonDisks.near (h : CommonDisks gₙ Ω c) (hu : u ∈ Ω) :
    ∀ᶠ v in 𝓝 u, ∀ n, dist (gₙ n v) c ≤ 2 * dist (gₙ n u) c ∧
      dist (gₙ n u) c ≤ 2 * dist (gₙ n v) c := by
  obtain ⟨r,hr,hd⟩ := h u hu
  filter_upwards [ball_mem_nhds u (show 0 < (1/64)*r by positivity)] with v hv n
  have hm : MapsTo (gₙ n) (ball u r) {z | z ≠ c} := fun _ hz => (hd n).2 _ hz
  have he := omitted (hd n).1 hm (show c ∉ {z | z ≠ c} from fun hh => hh rfl) le_rfl hv
  have hh := dist_triangle (gₙ n u) (gₙ n v) c
  rw [dist_comm (gₙ n u) (gₙ n v)] at hh
  constructor <;> linarith [dist_triangle (gₙ n v) (gₙ n u) c,dist_nonneg (x := gₙ n u) (y := c)]

theorem CommonDisks.compare (h : CommonDisks gₙ Ω c) (hc : IsPreconnected Ω)
    (hu : u ∈ Ω) (hv : v ∈ Ω) : Relative gₙ c u v := by
  refine (hc.induction₂ (fun x y => Relative gₙ c x y ∧ Relative gₙ c y x)
    ?_ ?_ ?_ hu hv).1
  · intro x hx
    filter_upwards [(h.near hx).filter_mono nhdsWithin_le_nhds] with z hz
    exact ⟨⟨2,by norm_num,fun n => (hz n).1⟩,⟨2,by norm_num,fun n => (hz n).2⟩⟩
  · intro x y z _ _ _ a b
    exact ⟨a.1.trans b.1,b.2.trans a.2⟩
  exact fun _ _ _ _ a => a.symm

end LeanLibrary.EscapePaths
