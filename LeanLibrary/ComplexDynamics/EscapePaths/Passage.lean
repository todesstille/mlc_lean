module

public import LeanLibrary.ComplexDynamics.EscapePaths.SafeDisks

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

/-- The perturbed path consists of escaping parameters when every
moving target escapes. The target need not be an iterate on D. -/
theorem SafeDisks.escape (h : SafeDisks F D k b r δ) (a : MarkedPath F D k b q)
    (s : Sheet F D) (hg : Family F D G) (hr : Reads F D G E) (hd : Deforms b q r C)
    (he : ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall (b t) r, C n t z ∈ E n z) :
    ∀ᶠ n in atTop, ∃ f, Route (residual G k C n) b r f ∧
      ∀ t, turn (f t) ∈ E n (f t) := by
  have hp : 0 < δ*r/8 := by have := h.phase.lower; have := h.phase.pos; positivity
  filter_upwards [h.move a s hg hr,hd.analytic,hd.joint,
    Metric.tendstoUniformlyOn_iff.mp hd.limit _ hp,he] with n hn ha hc hh he'
  obtain ⟨f,hf,ht⟩ := hn (C n) ha hc (fun t z hz => by
    rw [← dist_eq_norm,dist_comm]; exact (hh (t,z) hz).le)
  exact ⟨f,hf,fun t => (ht t).mpr (he' t _ (mem_closedBall.mpr (by linarith [hf.near t,hf.pos])))⟩

/-- Long middle part of §5.3. The tolerance and radius are chosen
before the integer shift. For each fixed shift the threshold in the
perturbation family is independent of the number of path segments. -/
theorem Exit.middle (h : Exit F D k (turn a)) (s : Sheet F D) (he : 0 < ε) :
    ∃ r η, 0 < r ∧ r < ε ∧ 0 < η ∧
      ∀ (m : ℤ) {G E}, Family F D G → Reads F D G E →
      ∀ᶠ n in atTop, ∀ T : J → ℂ → ℂ,
        (∀ t, AnalyticOnNhd ℂ (T t) (closedBall (a+m) (2*r))) →
        ContinuousOn (uncurry T) (univ ×ˢ closedBall (a+m) r) →
        (∀ t, ∀ z ∈ closedBall (a+m) (2*r), ‖T t z - phaseMark F k a‖ ≤ η) →
        (∀ t, ∀ z ∈ closedBall (a+m) r, T t z ∈ E n z) →
        ∃ f, Route (fun t z => moved G k n z - T t z) (fun _ => a+m) r f ∧
          ∀ t, turn (f t) ∈ E n (f t) := by
  have ha : MarkedPath F D k (fun _ => a) (fun _ => phaseMark F k a) :=
    ⟨continuous_const,fun _ => h.exit,fun _ => ⟨h.before,rfl⟩⟩
  obtain ⟨r,δ,hr,hd⟩ := ha.safe_disks s he
  have hh := hd.phase.pos
  have hl := hd.phase.lower
  refine ⟨r,δ*r/8,hh,hr,by positivity,?_⟩
  intro m G E hg hE
  filter_upwards [(hd.translate s m).move (ha.translate m) s hg hE] with n hn T ht hc hu hy
  obtain ⟨f,hf,hf'⟩ := hn T ht (hc.mono fun _ hz => ⟨mem_univ _,hz⟩) hu
  exact ⟨f,hf,fun t => (hf' t).mpr (hy t _ (mem_closedBall.mpr (by
    linarith [show dist (f t) (a+m) ≤ r/2 from hf.near t])))⟩

end LeanLibrary.EscapePaths
