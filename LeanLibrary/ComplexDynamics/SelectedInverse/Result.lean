module

public import LeanLibrary.ComplexDynamics.SelectedInverse.Germ

/-! SelectedInverse — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SelectedInverse

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

/-- Local convergence of two candidate lifts forces agreement, with no
global injectivity assumption. -/
theorem match_at (hf : Moves F f x) (hd : deriv f x ≠ 0)
    (hu : Joint X z x) (hv : Joint Y z x) :
    ∀ᶠ p in along z, F p.1 (X p.1 p.2) = F p.1 (Y p.1 p.2) →
      X p.1 p.2 = Y p.1 p.2 := by
  obtain ⟨r,hr,hi⟩ := hf.local_inj hd
  filter_upwards [index_limit.eventually hi,Tendsto.eventually hu (ball_mem_nhds _ hr),
    Tendsto.eventually hv (ball_mem_nhds _ hr)] with p ht ha hb he using ht ha hb he

theorem match_on (hk : IsCompact K)
    (hf : ∀ z ∈ K, Moves F f (u z)) (hd : ∀ z ∈ K, deriv f (u z) ≠ 0)
    (hx : ∀ z ∈ K, Joint X z (u z)) (hy : ∀ z ∈ K, Joint Y z (u z)) :
    ∀ᶠ i in atTop, ∀ z ∈ K, F i (X i z) = F i (Y i z) → X i z = Y i z :=
  AnalyticMotion.compact hk (P := fun i z => F i (X i z) = F i (Y i z) → X i z = Y i z)
    (fun z hz => match_at (hf z hz) (hd z hz) (hx z hz) (hy z hz))

structure Regular (F G : ℕ → ℂ → ℂ) (f g u : ℂ → ℂ) (z : ℂ) : Prop where
  source : Moves F f (u z)
  simple : deriv f (u z) ≠ 0
  target : Moves G g z
  branch : ContinuousAt u z
  solves : ∀ᶠ t in 𝓝 z, f (u t) = g t

theorem Regular.motion (h : Regular F G f g u z) : Moves (pick F u G) u z :=
  (solve h.source h.simple h.branch h.target h.solves).1

theorem Regular.valid (h : Regular F G f g u z) (hd : ∀ᶠ p in along (u z), D p.1 p.2) :
    ∀ᶠ p in along z, D p.1 (pick F u G p.1 p.2) ∧
      AnalyticAt ℂ (pick F u G p.1) p.2 ∧ F p.1 (pick F u G p.1 p.2) = G p.1 p.2 ∧
      deriv (F p.1) (pick F u G p.1 p.2) ≠ 0 :=
  (h.motion.limit.pair.eventually hd).and
    (h.motion.regular.and (solve h.source h.simple h.branch h.target h.solves).2)

theorem persist (hk : IsCompact K) (h : ∀ z ∈ K, Regular F G f g u z)
    (hd : ∀ z ∈ K, ∀ᶠ p in along (u z), D p.1 p.2) :
    ∀ᶠ i in atTop, ∀ z ∈ K, D i (pick F u G i z) ∧
      AnalyticAt ℂ (pick F u G i) z ∧ F i (pick F u G i z) = G i z ∧
      deriv (F i) (pick F u G i z) ≠ 0 :=
  AnalyticMotion.compact hk (P := fun i z => D i (pick F u G i z) ∧
    AnalyticAt ℂ (pick F u G i) z ∧ F i (pick F u G i z) = G i z ∧
    deriv (F i) (pick F u G i z) ≠ 0) (fun z hz => (h z hz).valid (hd z hz))

end LeanLibrary.SelectedInverse
