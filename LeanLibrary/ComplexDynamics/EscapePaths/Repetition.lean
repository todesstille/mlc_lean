module

public import LeanLibrary.ComplexDynamics.EscapePaths.Develop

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

open TauCeti

theorem outer_reach {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {f : A → ℂ}
    (hf : Continuous f) (he : ∀ t, target (f t) ∉ closure D) {t : A}
    (ht : f t ∈ outer D u) (x : A) : f x ∈ outer D u := by
  have hc : range f ⊆ target ⁻¹' (closure D)ᶜ := range_subset_iff.mpr he
  unfold outer at ht ⊢
  rw [connectedComponentIn_eq ht]
  exact (isPreconnected_range hf).subset_connectedComponentIn
    (mem_range_self t) hc (mem_range_self x)

theorem outer_horizontal (hu : ∀ t : ℝ, target (u+t) ∉ closure D) (t : ℝ) :
    u+t ∈ outer D u :=
  outer_reach (continuous_const.add continuous_ofReal) hu (t := 0)
    (by simpa using (show u+(↑(0:ℝ):ℂ) ∈ outer D (u+(↑(0:ℝ):ℂ))
      from mem_connectedComponentIn (hu 0))) t

theorem Developed.horizontal (h : Developed F D (k+1) u X) (s : Sheet F D)
    (hg : Branch F D k g r) (ha : g u = X u) (hr : u ∈ high r)
    (hu : ∀ t : ℝ, target (u+t) ∉ closure D) (t : ℝ) : g (u+t) = X (u+t) := by
  have hc : Continuous (fun t : ℝ => u+t) := continuous_const.add continuous_ofReal
  have hm (t : ℝ) : u+t ∈ high r := by simpa [high] using hr
  have he := s.agree (hg.hol.continuousOn.comp_continuous hc hm)
    (h.cont.comp_continuous hc (outer_horizontal hu)) (fun t h => hu t (subset_closure h))
    (fun t => hg.sol _ (hm t)) (fun t => h.fiber _ (outer_horizontal hu t))
    (a := 0) (by simpa using ha)
  exact congrFun he t

/-- After n turns the return endpoint depends only on the logarithmic
endpoint. This identifies the solution obtained by traversing the actual
loop with the one reached by the excursion to large modulus. -/
theorem Developed.return_end (h : Developed F D (k+1) u X) (s : Sheet F D)
    (hg : Branch F D k g r) (ha : g u = X u) (hr : u ∈ high r)
    (hu : ∀ t : ℝ, target (u+t) ∉ closure D)
    (hq : Continuous q) (h0 : q 0 = u) (hn : ∀ t, target (q t) ∉ closure D)
    (n : ℕ) (hf : Continuous f) (hb : f 0 = g (u+n))
    (ht : ∀ t, f t ∈ Fiber F D (target (q t)) (k+1)) :
    f 1 = X (q 1+n) := by
  have hc : Continuous (fun t => q t + n) := hq.add continuous_const
  have he (t : J) : target (q t+n) ∉ closure D := by rw [target_nat]; exact hn t
  have hh : q 0+n ∈ outer D u := by
    rw [h0]; simpa using outer_horizontal hu n
  have hm := outer_reach hc he (t := 0) hh
  have H := s.agree hf (h.cont.comp_continuous hc hm)
    (fun t h => hn t (subset_closure h)) ht (fun t => by
      rw [← target_nat (q t) n]; exact h.fiber _ (hm t))
    (a := 0) (by simpa [hb,h0] using h.horizontal s hg ha hr hu n)
  exact congrFun H 1

end LeanLibrary.EscapePaths
