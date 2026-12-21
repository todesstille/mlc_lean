module

public import LeanLibrary.ComplexDynamics.Tuning.FiberTests
public import LeanLibrary.ComplexDynamics.Tuning.FullGraph
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! A non-isolated fiber point forces the entire parameter disk into the
Mandelbrot set, by analytic continuation of the marked orbit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

variable {M : ℂ → ℂ ≃ₜ ℂ}

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

theorem moving_iterate (h : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (fun t => (quadraticMap t)^[n] (f t)) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [iterate_succ_apply',quadraticMap]
    exact (ih.pow 2).add differentiableOn_id

theorem FiberTests.continue (h : FiberTests n c d K A W U M Z)
    (hu : IsOpen U) (hp : IsPreconnected U) (hc : c ∈ U)
    (ha : ∃ᶠ t in 𝓝[≠] c, Matches ((quadraticMap c)^[n]) ((quadraticMap t)^[n]) A
      (M t) (Z t) ∧ M t c = t) :
    ∀ t ∈ U, Matches ((quadraticMap c)^[n]) ((quadraticMap t)^[n]) A (M t) (Z t) ∧ M t c = t := by
  have prop {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
      (he : ∃ᶠ t in 𝓝[≠] c, f t = g t) : EqOn f g U :=
    (hf.analyticOnNhd hu).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hu) hp hc he
  intro t ht
  exact ⟨⟨fun z hz => prop (h.motion z) (h.exterior z) (ha.mono fun _ hh => hh.1.1 hz) ht,
    fun z hz => prop (h.motion _) (moving_iterate (h.motion z) n)
      (ha.mono fun _ hh => hh.1.2 z hz) ht⟩,
    prop (h.motion c) differentiableOn_id (ha.mono fun _ hh => hh.2) ht⟩

/-- Boundedness at the sampled times suffices, even before we know that
the moving parameter belongs to the Mandelbrot set. -/
theorem parameter_of_returns (hn : 0 < n) (hk : IsCompact K)
    (h : ∀ i : ℕ, ((quadraticMap t)^[n])^[i] t ∈ K) : t ∈ mandelbrotSet := by
  have hm : t ∈ filled t := by
    apply potential_zero.mp
    by_contra he
    have hpos : 0 < potential t t := lt_of_le_of_ne
      (Polynomial.dynamicalGreen_nonneg (by simp) t) (Ne.symm he)
    obtain ⟨B,hB⟩ := hk.bddAbove_image (continuous_potential t).continuousOn
    have htwo : 1 < (2 : ℝ)^n := one_lt_pow₀ (by norm_num) hn.ne'
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (B / potential t t) htwo
    have hh := hB (mem_image_of_mem (potential t) (h i))
    rw [heights_return (fun w => quadratic_height t w n) t i] at hh
    exact ((div_lt_iff₀ hpos).mp hi).not_ge hh
  apply mem_mandelbrotSet_iff.mpr
  apply (filled_iter_iff t 0 1).mp
  simpa [quadraticMap] using hm

theorem marked_parameter (hn : 0 < n) (hk : IsCompact K) (hc : c ∈ K)
    (he : K = staysIn ((quadraticMap c)^[n]) A)
    (h : Matches ((quadraticMap c)^[n]) ((quadraticMap t)^[n]) A Q l) (ht : Q c = t) :
    t ∈ mandelbrotSet := by
  apply parameter_of_returns hn (hk.image Q.continuous)
  rw [he] at hc ⊢
  intro i
  refine ⟨_,stays_shift hc i,?_⟩
  induction i with
  | zero => exact ht
  | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',h.2 _ (hc i),ih]

theorem disk_minus_finite (hr : 0 < r) (he : E.Finite) :
    IsPreconnected (ball c r \ E) := by
  let L : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall c r
  have hs : L.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : L.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hi : (L ⁻¹' E).Finite := he.preimage (L.injOn.mono (by rw [hs]; exact subset_univ _))
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hm : L '' (L ⁻¹' E)ᶜ = ball c r \ E := by
    rw [← ht]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨L.map_source (by rw [hs]; trivial),hy⟩
    intro hz
    refine ⟨L.symm z,?_,L.right_inv hz.1⟩
    change L (L.symm z) ∉ E
    rw [L.right_inv hz.1]
    exact hz.2
  rw [← hm]
  exact (hi.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected.image _
    (L.continuousOn.mono (by rw [hs]; exact subset_univ _))

theorem avoids_finite (he : E.Finite) (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, y ∉ E := by
  have hn : z ∉ E \ {z} := fun h => h.2 rfl
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((he.sdiff : (E \ {z}).Finite).isClosed.isOpen_compl.mem_nhds hn)] with y hy h he
  exact h ⟨he,hy⟩

theorem finite_test_disk (h : FiniteTest mandelbrotSet K E) (hk : IsClosed K)
    (hr : 0 < r) (hi : ball c r ⊆ mandelbrotSet) (ha : ∃ᶠ y in 𝓝[≠] c, y ∈ K) :
    ball c r ⊆ K := by
  have hb : ∀ᶠ y in 𝓝[≠] c, y ∈ ball c r \ E :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr))
      (avoids_finite h.finite c)
  obtain ⟨z,hz,hz'⟩ := (ha.and_eventually hb).exists
  have local_eq (x : ℂ) (hx : x ∈ ball c r \ E) :
      ∀ᶠ y in 𝓝[ball c r \ E] x, x ∈ K ↔ y ∈ K := by
    have hh := nhdsWithin_mono x (sdiff_subset.trans hi : ball c r \ E ⊆ mandelbrotSet)
    by_cases hn : x ∈ K
    · filter_upwards [hh (h.holds x hn hx.2)] with y hy using iff_of_true hn hy
    filter_upwards [hh (h.fails x (hi hx.1) hn)] with y hy using iff_of_false hn hy
  have subset : ball c r \ E ⊆ K := fun y hy =>
    ((disk_minus_finite hr h.finite).induction₂ (fun x y => x ∈ K ↔ y ∈ K)
      local_eq (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hz' hy).mp hz
  intro x hx
  refine hk.mem_of_tendsto (show Tendsto id (𝓝[≠] x) (𝓝 x) from nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),avoids_finite h.finite x]
      with y hy h' using subset ⟨hy,h'⟩

theorem disk_in_return (hw : WakeData α β m w) (hr : 0 < r) (hi : ball c r ⊆ mandelbrotSet)
    (ha : ∃ᶠ y in 𝓝[≠] c, y ∈ returnLocus α β m w) : ball c r ⊆ returnLocus α β m w := by
  rw [returnLocus] at ha ⊢
  exact subset_iInter fun j => finite_test_disk (finite_return_frontier hw j)
    (sample_compact hw j).isClosed hr hi (ha.mono fun _ h => mem_iInter.mp h j)

end Variation

end LeanLibrary.Tuning
