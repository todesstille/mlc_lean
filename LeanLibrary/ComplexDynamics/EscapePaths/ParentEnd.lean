module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletAccess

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem inhabited_high (r : ℝ) : (high r).Nonempty :=
  ⟨⟨0,r+1⟩,show r < r+1 by linarith⟩

/-- Pull a nonconstant end through the parent, including sheets above 1. -/
theorem Sheet.pull_end {y : ℂ} (h : Sheet F D) (d : DisksAt F D 1)
    (hg : ContinuousOn g (high r)) (hm : MapsTo g (high r) D)
    (hy : y ≠ 0) (ht : Tendsto (F ∘ g) atHeight (𝓝 y))
    (hn : ∀ᶠ z in atHeight, F (g z) ≠ y) :
    ∃ a ∈ D, F a = y ∧ Tendsto g atHeight (𝓝 a) := by
  have hh : DisksAt F D y := by
    rcases eq_or_ne y 1 with rfl|hne
    · exact d
    exact h.regular_disks ⟨hy,hne⟩
  obtain ⟨δ,hd,hδ⟩ := hh.inner (by norm_num : (0:ℝ) < 1/64) (by norm_num)
  obtain ⟨B,hB,hb⟩ := late (ht.eventually (ball_mem_nhds _ hd)) r
  have hs := high_mono hB.le
  have hc : IsConnected (high B) := ⟨inhabited_high B,(high_convex B).isPreconnected⟩
  obtain ⟨Z,T,hZ,hD,hZ'⟩ := hδ _ (hc.image g (hg.mono hs))
    (image_subset_iff.mpr (hm.mono_left hs)) (by rintro _ ⟨z,hz,rfl⟩; exact hb z hz)
  have he := (disk_shrink hZ hD (le_refl _) (le_refl _) hZ').1
  have hk := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,h.bd.subset he⟩
  obtain ⟨a,ha,hh⟩ := analytic_trap hg hk
    ((above B).mono fun _ hz => subset_closure (mem_image_of_mem g hz)) (h.hol.mono he) ht hn
  exact ⟨a,he ha,hh⟩

theorem PassageCharts.distinct (h : PassageCharts F D Y U L A₀) :
    Injective (fun n : ℕ => F^[n] 1) := by
  intro i j he
  change F^[i] 1 = F^[j] 1 at he
  have hh : U ((i+1:ℕ):ℂ) = U ((j+1:ℕ):ℂ) := by
    rw [← h.post_mark _ (Nat.succ_pos _),← h.post_mark _ (Nat.succ_pos _),
      iterate_succ_apply',iterate_succ_apply',he]
  have hi (n : ℕ) : ((n+1:ℕ):ℂ) ∈ inlet := by
    change 0 < ((n+1:ℕ):ℂ).re
    rw [natCast_re]; positivity
  exact Nat.succ.inj (Nat.cast_injective (R := ℂ) (h.inj (hi i) (hi j) hh))


/-- Local data used before taking a bounded central component. In
particular, the source of the very first passage can be the whole plane. -/
structure Planar (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  op : IsOpen D
  hol : AnalyticOnNhd ℂ F D
  fixed : F 0 = 0
  derivative : ∀ {u}, u ∈ D → F u ∈ regular_values → deriv F u ≠ 0

def Pullable (F : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ {g : ℂ → ℂ} {r : ℝ} {y : ℂ}, ContinuousOn g (high r) → MapsTo g (high r) D →
    y ≠ 0 → Tendsto (F ∘ g) atHeight (𝓝 y) → (∀ᶠ z in atHeight, F (g z) ≠ y) →
    ∃ a ∈ D, F a = y ∧ Tendsto g atHeight (𝓝 a)

theorem Sheet.planar (h : Sheet F D) : Planar F D :=
  ⟨h.op,h.hol,h.fixed,fun hu => h.derivative hu⟩

theorem Sheet.pullable (h : Sheet F D) (d : DisksAt F D 1) : Pullable F D :=
  fun {_ _ _} => h.pull_end d

end LeanLibrary.EscapePaths
