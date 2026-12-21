module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalEquality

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

variable {fₙ : ℕ → J → ℂ}

theorem eventual_select {P : ℕ → (J → ℂ) → Prop}
    (h : ∀ᶠ n in atTop, ∃ f, P n f) : ∃ f : ℕ → J → ℂ, ∀ᶠ n in atTop, P n (f n) := by
  have H (n : ℕ) : ∃ f, (∃ g, P n g) → P n f := by
    by_cases hn : ∃ g, P n g
    · obtain ⟨g,hg⟩ := hn
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose f hf using H
  exact ⟨f,h.mono fun n hn => hf n hn⟩

theorem SafeDisks.select (h : SafeDisks F D k b r δ) (a : MarkedPath F D k b q)
    (s : Sheet F D) (hg : Family F D G) (hr : Reads F D G E) (hd : Deforms b q r C)
    (he : ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall (b t) r, C n t z ∈ E n z) :
    ∃ f, TendstoUniformly f b atTop ∧
      ∀ᶠ n in atTop, Route (residual G k C n) b r (f n) ∧
        ∀ t, turn (f n t) ∈ E n (f n t) := by
  obtain ⟨f,hf⟩ := eventual_select (h.escape a s hg hr hd he)
  refine ⟨f,Metric.tendstoUniformly_iff.mpr ?_,hf⟩
  intro ε he'
  filter_upwards [hf,h.phase.stable a s hg hd he'] with n hn hm t
  exact (dist_comm _ _).trans_lt (hm _ hn.1 t)

theorem Route.attach {t s : J} {g : J → ℂ}
    (h' : Route T q R g) (ht : dist (b t) (q s) < R)
    (he : dist (f t) (b t) < R) (hz : T s (f t) = 0) : f t = g s :=
  h'.only _ _ (mem_closedBall.mpr (by linarith [dist_triangle (f t) (b t) (q s)])) hz

/-- At the endpoint of the long path either side can supply the known
root. This version allows the centres to differ by a fixed small error. -/
theorem attach_limit {T : ℕ → J → ℂ → ℂ} {g : ℕ → J → ℂ} {t s : J}
    (h : Tendsto (fun n => fₙ n t) atTop (𝓝 (b t)))
    (hg : ∀ᶠ n in atTop, Route (T n) q R (g n)) (ht : dist (b t) (q s) < R)
    (hz : ∀ᶠ n in atTop, T n s (fₙ n t) = 0) :
    ∀ᶠ n in atTop, fₙ n t = g n s := by
  have hR : 0 < R := (dist_nonneg.trans_lt ht)
  filter_upwards [hg,hz,Metric.tendsto_nhds.mp h _ hR] with n hn he ha using
    hn.attach (f := fₙ n) (b := b) ht ha he

end LeanLibrary.EscapePaths
