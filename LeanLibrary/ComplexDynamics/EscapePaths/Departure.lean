module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstSeam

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

/-- A fixed simple exit supplies both the middle disk and a starting
point for the next, shorter, compact path. -/
structure Anchor (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (a : ℂ) (r δ : ℝ) : Prop where
  exit : Exit F D k (turn a)
  safe : SafeDisks F D k (fun _ => a) r δ

theorem Exit.anchor (h : Exit F D k (turn a)) (s : Sheet F D) (he : 0 < ε) :
    ∃ r δ, r < ε ∧ Anchor F D k a r δ := by
  have ha : MarkedPath F D k (fun _ => a) (fun _ => phaseMark F k a) :=
    ⟨continuous_const,fun _ => h.exit,fun _ => ⟨h.before,rfl⟩⟩
  obtain ⟨r,δ,hr,hd⟩ := ha.safe_disks s he
  exact ⟨r,δ,hr,h,hd⟩

theorem Anchor.translate (h : Anchor F D k a r δ) (s : Sheet F D) (m : ℤ) :
    Anchor F D k (a+m) r δ :=
  ⟨by rw [turn_add_int]; exact h.exit,h.safe.translate s m⟩

theorem Anchor.path (h : Anchor F D k a r δ) :
    MarkedPath F D k (fun _ => a) (fun _ => phaseMark F k a) :=
  ⟨continuous_const,fun _ => h.exit.exit,fun _ => ⟨h.exit.before,rfl⟩⟩

theorem Anchor.start (h : Anchor F D k a r δ) (s : Sheet F D)
    (hp : ‖p-phaseMark F k a‖ ≤ δ*r/8) :
    ∃ z, dist z a < r ∧ turn z ∈ Fiber F D p k := by
  have he : 0 < δ*r/8 := by have := h.safe.phase.lower; have := h.safe.phase.pos; positivity
  obtain ⟨f,hf⟩ := h.safe.phase.solve (g := phaseMark F k) (T := fun _ _ => p)
    h.path ((s.phase_analytic k).mono h.safe.phase.active)
    (fun _ => analyticOnNhd_const) continuousOn_const (fun _ _ => by simpa using he.le)
    (fun _ _ _ => hp)
  have hh : dist (f 0) a < r := (hf.near 0).trans_lt (half_lt_self hf.pos)
  have hw : f 0 ∈ disks (fun _ => a) r :=
    mem_iUnion.mpr ⟨0,mem_closedBall.mpr (by linarith [hf.pos])⟩
  exact ⟨f 0,hh,h.safe.phase.active hw,sub_eq_zero.mp (hf.root 0)⟩

theorem Anchor.depart (h : Anchor F D k a r δ) (s : Sheet F D) (d : DisksAt F D 1)
    (hq : Continuous q) (hn : ∀ t, q t ∉ D)
    (hp : ‖q 0-phaseMark F k a‖ ≤ δ*r/8) :
    ∃ b, MarkedPath F D k b q ∧ dist (b 0) a < r := by
  obtain ⟨z,hz,h0⟩ := h.start s hp
  obtain ⟨b,hb,hb0⟩ := s.marked_path d hq hn h0
  exact ⟨b,hb,by rw [hb0]; exact hz⟩

end LeanLibrary.EscapePaths
