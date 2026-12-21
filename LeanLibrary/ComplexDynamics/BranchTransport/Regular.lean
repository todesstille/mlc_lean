module

public import LeanLibrary.ComplexDynamics.BranchTransport.Fold

/-! Choice of a nearby root at regular points, independently of local inverse neighborhoods. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BranchTransport

open LeanLibrary.AnalyticMotion
open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- The selected preimage uses only the old point and the new target. -/
def first (f : ℂ → ℂ) (x y : ℂ) :=
  Classical.epsilon (fun z => f z = y ∧ ∀ w, f w = y → dist w x ≤ dist z x → w = z)

theorem first_eq (he : f z = y)
    (hu : ∀ w, f w = y → dist w x ≤ dist z x → w = z) : first f x y = z := by
  have hh := Classical.epsilon_spec (p := fun z => f z = y ∧
    ∀ w, f w = y → dist w x ≤ dist z x → w = z) ⟨z,he,hu⟩
  rcases le_total (dist (first f x y) x) (dist z x) with h|h
  · exact hu _ hh.1 h
  exact (hh.2 _ he h).symm

theorem first_near (ha : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f x) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧
      ∀ᶠ q in 𝓝 x ×ˢ 𝓝 (f x), first f q.1 q.2 = g q.2 := by
  let g := ha.hasStrictDerivAt.localInverse f (deriv f x) x hd
  have hg : AnalyticAt ℂ g (f x) := ha.analyticAt_localInverse hd
  have hl : ∀ᶠ z in 𝓝 x, g (f z) = z := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ y in 𝓝 (f x), f (g y) = y := ha.hasStrictDerivAt.eventually_right_inverse hd
  refine ⟨g,hg,hl,hr,?_⟩
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp hl
  have ht := hg.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  have hx : ∀ᶠ z in 𝓝 x, dist z x < r/3 := ball_mem_nhds x (by positivity)
  have he := hr.and (Metric.tendsto_nhds.mp ht (r/3) (by positivity))
  filter_upwards [tendsto_fst.eventually hx,tendsto_snd.eventually he] with ⟨z,y⟩ hz hy'
  obtain ⟨hy,h'⟩ := hy'
  change dist z x < r/3 at hz
  change dist (g y) x < r/3 at h'
  change first f z y = g y
  apply first_eq hy
  intro w hw hle
  have hm : w ∈ ball x r := by
    rw [mem_ball]
    linarith [dist_triangle w z x,dist_triangle_right (g y) z x]
  have he : g (f w) = w := hb hm
  rw [hw] at he
  exact he.symm

theorem unique_preimage (ha : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0)
    (hu : Joint F x x) (hv : Joint G x x) :
    ∀ᶠ p in along x, f (F p.1 p.2) = f (G p.1 p.2) → F p.1 p.2 = G p.1 p.2 := by
  obtain ⟨g,_,hl,_⟩ := first_near ha hd
  filter_upwards [Tendsto.eventually hu hl,Tendsto.eventually hv hl] with p hf hg he
  exact hf.symm.trans ((congrArg g he).trans hg)

def regular (f : ℂ → ℂ) (F : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := first f z (F n (f z))

theorem regular_move (ha : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) (h : Moves F id (f x)) :
    Moves (regular f F) id x ∧
      ∀ᶠ p in along x, f (regular f F p.1 p.2) = F p.1 (f p.2) := by
  obtain ⟨g,hg,hl,hr,he⟩ := first_near ha hd
  have ht := h.comp (stationary ha)
  have hy : Joint (fun n => F n ∘ f) x (f x) := ht.limit
  have hh : ∀ᶠ p in along x, regular f F p.1 p.2 = g (F p.1 (f p.2)) :=
    (point_limit.prodMk (show Tendsto _ _ _ from hy)).eventually he
  refine ⟨((stationary hg).comp (f := f) ht).congr hh (hl.mono fun _ hz => hz.symm),?_⟩
  filter_upwards [hh,Tendsto.eventually hy hr] with p hp hq
  rw [hp]
  exact hq

end LeanLibrary.BranchTransport
