module

public import LeanLibrary.ComplexDynamics.EscapePaths.Reading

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

structure SafeDisks (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (b : J → ℂ) (r δ : ℝ) : Prop where
  phase : PhaseDisks F D k b r δ
  safe : disks b r ⊆ markedRegion F D k

theorem MarkedPath.safe_disks (a : MarkedPath F D k b q) (s : Sheet F D) (he : 0 < ε) :
    ∃ r δ, r < ε ∧ SafeDisks F D k b r δ := by
  have hh : range b ⊆ markedRegion F D k := by
    rintro _ ⟨t,rfl⟩
    refine ⟨(a.fiber t).1,?_⟩
    change mark F k (turn (b t)) ≠ 0
    rw [(a.fiber t).2]
    exact fun h => a.outside t (h.symm ▸ s.inside)
  obtain ⟨r,δ,hr,h⟩ := MovingPhase.windows (s.marked_open k)
    ((s.phase_analytic k).mono (show markedRegion F D k ⊆ phaseDomain F D k from fun _ hz => hz.1))
    (isCompact_range a.cont) hh (by rintro _ ⟨t,rfl⟩; exact a.nonzero s t) he
  refine ⟨r,δ,hr,⟨h.pos,h.lower,s.phase_analytic k,fun _ ha _ hz => (h.fits _ ha hz).1,
    h.slope,h.variation⟩,?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  exact h.fits _ (mem_range_self t) ht

theorem SafeDisks.translate (h : SafeDisks F D k b r δ) (s : Sheet F D) (m : ℤ) :
    SafeDisks F D k (fun t => b t + m) r δ := by
  have hp := h.phase.translate s m
  refine ⟨hp,fun z hz => ⟨hp.active hz,?_⟩⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  have hu : z - m ∈ closedBall (b t) (2*r) := by
    simpa [mem_closedBall,dist_eq_norm,sub_add_eq_sub_sub,sub_right_comm z (m:ℂ) (b t)] using ht
  have hh := (h.safe (mem_iUnion.mpr ⟨t,hu⟩)).2
  rw [← sub_add_cancel z (m:ℂ),phaseMark,comp_apply,turn_add_int]
  exact hh

theorem SafeDisks.move (h : SafeDisks F D k b r δ) (a : MarkedPath F D k b q)
    (s : Sheet F D) (hg : Family F D G) (hr : Reads F D G E) :
    ∀ᶠ n in atTop, ∀ T : J → ℂ → ℂ,
      (∀ t, AnalyticOnNhd ℂ (T t) (closedBall (b t) (2*r))) →
      ContinuousOn (uncurry T) (tubePath b r) →
      (∀ t, ∀ z ∈ closedBall (b t) (2*r), ‖T t z - q t‖ ≤ δ*r/8) →
      ∃ f, Route (fun t z => moved G k n z - T t z) b r f ∧
        ∀ t, turn (f t) ∈ E n (f t) ↔ T t (f t) ∈ E n (f t) := by
  have he : 0 < δ*r/8 := by have := h.phase.lower; have := h.phase.pos; positivity
  have hc := disks_compact a.cont r
  filter_upwards [hr.compact s hg hc h.safe,hg.compact s hc h.phase.active he] with n hn hm T ht hT hh
  obtain ⟨f,hf⟩ := h.phase.solve a hm.1 ht hT hm.2 hh
  refine ⟨f,hf,fun t => ?_⟩
  have hz : f t ∈ disks b r :=
    mem_iUnion.mpr ⟨t,mem_closedBall.mpr (by linarith [hf.near t, hf.pos])⟩
  rw [hn _ hz,sub_eq_zero.mp (hf.root t)]

end LeanLibrary.EscapePaths
