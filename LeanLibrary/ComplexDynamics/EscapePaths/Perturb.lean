module

public import LeanLibrary.ComplexDynamics.EscapePaths.Family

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

/-- Admissible deformation of the final target, measured only on the
chosen compact family of parameter disks. -/
structure Deforms (b q : J → ℂ) (r : ℝ) (C : ℕ → J → ℂ → ℂ) : Prop where
  analytic : ∀ᶠ n in atTop, ∀ t, AnalyticOnNhd ℂ (C n t) (closedBall (b t) (2*r))
  joint : ∀ᶠ n in atTop, ContinuousOn (uncurry (C n)) (tubePath b r)
  limit : TendstoUniformlyOn (fun n => uncurry (C n)) (q ∘ Prod.fst) atTop (tubePath b (2*r))

def residual (G : ℕ → ℂ × ℂ → ℂ) (k : ℕ) (C : ℕ → J → ℂ → ℂ) (n : ℕ)
    (t : J) (z : ℂ) := moved G k n z - C n t z

theorem PhaseDisks.move (h : PhaseDisks F D k b r δ) (a : MarkedPath F D k b q)
    (s : Sheet F D) (hg : Family F D G) (ht : Deforms b q r C) :
    ∀ᶠ n in atTop, ∃ f, Route (residual G k C n) b r f := by
  have he : 0 < δ*r/8 := by have := h.lower; have := h.pos; positivity
  filter_upwards [hg.compact s (disks_compact a.cont r) h.active he,
    ht.analytic,ht.joint,Metric.tendstoUniformlyOn_iff.mp ht.limit _ he] with n hn ha hc hh
  refine h.solve a hn.1 ha hc hn.2 (fun t z hz => ?_)
  rw [← dist_eq_norm,dist_comm]
  exact (hh (t,z) hz).le

theorem PhaseDisks.stable (h : PhaseDisks F D k b r δ) (a : MarkedPath F D k b q)
    (s : Sheet F D) (hg : Family F D G) (ht : Deforms b q r C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f, Route (residual G k C n) b r f →
      ∀ t, dist (f t) (b t) < ε := by
  obtain ⟨ρ,η,hρ,h'⟩ := a.windows s (lt_min he h.pos)
  have hl := lt_min_iff.mp hρ
  have hd : Deforms b q ρ C := by
    refine ⟨?_,?_,ht.limit.mono (fun z hz => closedBall_subset_closedBall (by linarith) hz)⟩
    · filter_upwards [ht.analytic] with n hn t
      exact (hn t).mono (closedBall_subset_closedBall (by linarith))
    · filter_upwards [ht.joint] with n hn
      exact hn.mono (fun z hz => closedBall_subset_closedBall hl.2.le hz)
  filter_upwards [h'.move a s hg hd] with n hn f hf t
  obtain ⟨g,hg⟩ := hn
  rw [hf.join (t := t) (s := t) hg rfl (fun _ => rfl)]
  linarith [hg.near t, hg.pos]

/-- Every solution of a compact path of simple exits persists under
a holomorphic family deformation. The number of return turns is fixed
first. No choice of a particular local root is needed. -/
theorem Sheet.persist (s : Sheet F D) (d : DisksAt F D 1)
    (hq : Continuous q) (hn : ∀ t, q t ∉ D) (h0 : turn a ∈ Fiber F D (q 0) k)
    (he : 0 < ε) :
    ∃ b r, MarkedPath F D k b q ∧ b 0 = a ∧ 0 < r ∧ r < ε ∧
      EscapePaths.disks b r ⊆ phaseDomain F D k ∧
      ∀ {G C}, Family F D G → Deforms b q r C →
        (∀ᶠ n in atTop, ∃ f, Route (residual G k C n) b r f) ∧
        ∀ η > 0, ∀ᶠ n in atTop, ∀ f, Route (residual G k C n) b r f →
          ∀ t, dist (f t) (b t) < η := by
  obtain ⟨b,hb,hb0⟩ := s.marked_path d hq hn h0
  obtain ⟨r,δ,hr,h⟩ := hb.windows s he
  exact ⟨b,r,hb,hb0,h.pos,hr,h.active,fun hg ht =>
    ⟨h.move hb s hg ht,fun _ => h.stable hb s hg ht⟩⟩

end LeanLibrary.EscapePaths
