module

public import LeanLibrary.ComplexDynamics.Surgery.Domains

/-! Douady–Hubbard straightening for bounded plane domains, in every degree at least two. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

open LeanLibrary.ProperDiskMap LeanLibrary.PolynomialLikeReturn
variable {U V K : Set ℂ} {y : ℂ}

/-- Douady–Hubbard, Theorem 1(a). The degree is specified by the
cardinality of one regular fiber. The chart and its inverse are
quasiconformal with a common global distortion bound. The
conjugacy holds on a neighborhood of the entire nonescaping set.
No assumption on its connectivity or the domain boundaries. -/
theorem straightening (h : PolynomialLike f D V) (hy : y ∈ V)
    (hF : Fiber f D y d) (hd : 2 ≤ d) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : Polynomial ℂ), P.natDegree = d ∧
      PlaneQC H ∧
      HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  obtain ⟨A,B,e,⟨X⟩,⟨Y⟩⟩ := exists_presentation h hy hF hd
  exact e.straighten X Y hd

theorem quadratic_fiber (h : QuadraticLike f D V) : ∃ y ∈ V, Fiber f D y 2 := by
  obtain ⟨h,⟨x,⟨hx,hc⟩,hu⟩,hf⟩ := h
  have hp : f x ∈ V := h.2.2.2.2.2.1 ▸ mem_image_of_mem f hx
  obtain ⟨y,hy,hn⟩ := (show ∀ᶠ y in 𝓝[≠] f x, y ∈ V ∧ y ≠ f x from
    Eventually.and (mem_nhdsWithin_of_mem_nhds (h.1.2.mem_nhds hp))
      self_mem_nhdsWithin).exists
  refine ⟨y,hy,fun z hz he hh => hn ?_,(hf y hy x hx hc).2 hn⟩
  exact he.symm.trans (congrArg f (hu z ⟨hz,hh⟩))

end LeanLibrary.Surgery
