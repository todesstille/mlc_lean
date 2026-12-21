module

public import LeanLibrary.ComplexDynamics.EscapePaths.Route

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

theorem phase_path (hb : Continuous b) (hn : ∀ t, b t ≠ 0) (h0 : turn a = b 0) :
    ∃ f : J → ℂ, Continuous f ∧ f 0 = a ∧ ∀ t, turn (f t) = b t := by
  obtain ⟨G,hG,hg⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => ⟨b t,hn t⟩,hb.subtype_mk _⟩ (kappa*a) (Subtype.ext h0.symm)
  refine ⟨fun t => G t / kappa,G.continuous.div_const _,?_,?_⟩
  · change G 0 / kappa = a
    rw [hg,mul_div_cancel_left₀ _ kappa_size.2.2]
  · intro t
    rw [turn,mul_div_cancel₀ _ kappa_size.2.2]
    exact congrArg Subtype.val (congrFun hG t)

def phaseDomain (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) :=
  {z | Active F D k (turn z)}

def phaseMark (F : ℂ → ℂ) (k : ℕ) := mark F k ∘ turn

structure MarkedPath (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (b q : J → ℂ) : Prop where
  cont : Continuous b
  outside : ∀ t, q t ∉ D
  fiber : ∀ t, turn (b t) ∈ Fiber F D (q t) k

theorem Sheet.marked_path (s : Sheet F D) (d : DisksAt F D 1)
    (hq : Continuous q) (hn : ∀ t, q t ∉ D)
    (h0 : turn a ∈ Fiber F D (q 0) k) :
    ∃ b, MarkedPath F D k b q ∧ b 0 = a := by
  obtain ⟨G,hG,hg,he⟩ := s.lift_path d hq hn h0
  have H (t : J) : Exit F D k (G t) := ⟨(he t).1,by rw [(he t).2]; exact hn _⟩
  obtain ⟨b,hb,hb0,h⟩ := phase_path hG (fun t => (H t).param s) hg.symm
  exact ⟨b,⟨hb,hn,fun t => by rw [h t]; exact he t⟩,hb0⟩

theorem Sheet.phase_open (s : Sheet F D) (k : ℕ) : IsOpen (phaseDomain F D k) :=
  (s.active_open k).preimage (continuous_iff_continuousAt.mpr fun z => (turn_deriv z).continuousAt)

theorem Sheet.phase_analytic (s : Sheet F D) (k : ℕ) :
    AnalyticOnNhd ℂ (phaseMark F k) (phaseDomain F D k) :=
  fun z hz => (s.analytic hz le_rfl).comp (turn_jet.1 z (mem_univ _))

theorem MarkedPath.nonzero (h : MarkedPath F D k b q) (s : Sheet F D) (t : J) :
    deriv (phaseMark F k) (b t) ≠ 0 := by
  have he : Exit F D k (turn (b t)) :=
    ⟨(h.fiber t).1,by rw [(h.fiber t).2]; exact h.outside t⟩
  have ht := (s.analytic he.before le_rfl).differentiableAt
  have hu := (turn_deriv (b t)).differentiableAt
  rw [phaseMark,deriv_comp _ ht hu]
  exact mul_ne_zero (he.simple s) (turn_regular _)

end LeanLibrary.EscapePaths
