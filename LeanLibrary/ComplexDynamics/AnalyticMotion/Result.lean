module

public import LeanLibrary.ComplexDynamics.AnalyticMotion.Chord

/-! Calculus for holomorphic families on varying neighborhoods. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem Moves.add (h : Moves F f x) (t : Moves G g x) :
    Moves (fun n y => F n y + G n y) (fun y => f y + g y) x := by
  refine ⟨h.analytic.add t.analytic,?_,?_⟩
  · filter_upwards [h.regular,t.regular] with p hf hg using hf.add hg
  filter_upwards [h.limits,t.limits] with y hf hg using Tendsto.add hf hg

theorem Moves.sub (h : Moves F f x) (t : Moves G g x) :
    Moves (fun n y => F n y - G n y) (fun y => f y - g y) x := by
  refine ⟨h.analytic.sub t.analytic,?_,?_⟩
  · filter_upwards [h.regular,t.regular] with p hf hg using hf.sub hg
  filter_upwards [h.limits,t.limits] with y hf hg using Tendsto.sub hf hg

theorem Moves.mul (h : Moves F f x) (t : Moves G g x) :
    Moves (fun n y => F n y * G n y) (fun y => f y * g y) x := by
  refine ⟨h.analytic.mul t.analytic,?_,?_⟩
  · filter_upwards [h.regular,t.regular] with p hf hg using hf.mul hg
  filter_upwards [h.limits,t.limits] with y hf hg using Tendsto.mul hf hg

theorem Moves.source (h : Moves F f x) (hg : g =ᶠ[𝓝 x] f) : Moves F g x :=
  h.congr (Eventually.of_forall fun _ => rfl) hg

theorem Moves.replace (h : Moves F f x) (hG : ∀ᶠ p in along x, G p.1 p.2 = F p.1 p.2) :
    Moves G f x := h.congr hG EventuallyEq.rfl

theorem Moves.near_id (h : Moves F id x) (he : 0 < ε) :
    ∀ᶠ p in along x, ‖F p.1 p.2 - p.2‖ < ε := h.close he

theorem Moves.maps (h : Moves F f x) (hs : S ∈ 𝓝 (f x)) :
    ∀ᶠ p in along x, F p.1 p.2 ∈ S := h.limit hs

theorem Moves.subsequence (h : Moves F f x) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Moves (F ∘ u) f x :=
  ⟨h.analytic,((hu.comp index_limit).prodMk point_limit).eventually h.regular,
    h.limits.mono fun _ hy => hy.eval (hu.comp index_limit) point_limit⟩

end LeanLibrary.AnalyticMotion
