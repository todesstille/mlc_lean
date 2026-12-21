module

public import LeanLibrary.ComplexDynamics.EscapePaths.BackwardCover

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

theorem Backward.branches (h : Backward F D ξ) (s : RegularCover F D)
    (ho : IsOpen Ω) (hs : IsSimplyConnected Ω) (hu : u ∈ Ω) (hr : S ⊆ regular_values)
    (he : ∀ z ∈ D, F z ∈ S → z ∈ S)
    (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω S) (h0 : g u = ξ 0) :
    ∃ gₙ, Branches F D S Ω g gₙ ∧ ∀ n, gₙ n u = ξ n := by
  let A (n : ℕ) := {f : ℂ → ℂ // AnalyticOnNhd ℂ f Ω ∧ MapsTo f Ω S ∧ f u = ξ n}
  have hh (n : ℕ) (f : A n) : ∃ Y : A (n+1), MapsTo Y.val Ω D ∧
      ∀ z ∈ Ω, F (Y.val z) = f.val z := by
    obtain ⟨Y,ha,h₁,h₂,h₃⟩ := s.lift ho hs hu f.property.1
      (f.property.2.1.mono_right hr) (h.inside n) ((h.step n).trans f.property.2.2.symm)
    have h₄ : MapsTo Y Ω S :=
      fun z hz => he _ (h₂ hz) (by rw [h₃ z hz]; exact f.property.2.1 hz)
    exact ⟨⟨Y,ha,h₄,h₁⟩,h₂,h₃⟩
  let B : (n : ℕ) → A n :=
    Nat.rec (motive := A) ⟨g,hg,hm,h0⟩ (fun n f => (hh n f).choose)
  exact ⟨fun n => (B n).val,
    ⟨rfl,fun n => (B n).property.1,fun n => (B n).property.2.1,
      fun n => (hh n (B n)).choose_spec.1,fun n => (hh n (B n)).choose_spec.2⟩,
    fun n => (B n).property.2.2⟩

theorem Branches.iterate (h : Branches F D S Ω g gₙ) (hz : u ∈ Ω) (n : ℕ) :
    F^[n] (gₙ n u) = g u := by
  induction n with
  | zero => rw [h.start,iterate_zero_apply]
  | succ n ih => rw [iterate_succ_apply,h.step _ _ hz,ih]

theorem Branches.disks (h : Branches F D S Ω g gₙ) (ho : IsOpen Ω)
    (hn : ∀ z ∈ Ω, deriv g z ≠ 0) (hc : c ∉ S) : CommonDisks gₙ Ω c := by
  intro z hz
  have ha := h.analytic 0 z hz
  rw [h.start] at ha
  obtain ⟨W,hw,hi⟩ := (exists_injOn_nhds_iff_deriv_ne_zero ha).mpr (hn z hz)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hw (ho.mem_nhds hz))
  have hh : ball z r ⊆ Ω := hb.trans inter_subset_right
  refine ⟨r,hr,fun n => ⟨⟨hr,(h.analytic n).mono hh,?_⟩,?_⟩⟩
  · intro x hx y hy he
    apply hi (hb hx).1 (hb hy).1
    rw [← h.iterate (hh hx) n,← h.iterate (hh hy) n,he]
  exact fun x hx he => hc (he ▸ h.avoids n (hh hx))

end LeanLibrary.EscapePaths
