module

public import LeanLibrary.ComplexDynamics.Surgery.Normalization
public import LeanLibrary.ComplexDynamics.MilnorGeometry.Result

/-! Existence and uniqueness for the quadratic-like restrictions used in satellite renormalization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet
  LeanLibrary.MarkedStraightening LeanLibrary.PolynomialLikeReturn
variable {K D V : Set ℂ} {P Q : ℂ[X]} {α β c : ℂ}

open LeanLibrary.DirectMotion

theorem marked (hh : HybridStraightening f K (quadraticPoly c) H.toOpenPartialHomeomorph) :
    Straightens f K c H := by
  obtain ⟨U,hu,hk,_,_,hp⟩ := hh.conjugates
  refine ⟨hh.filled_image,U,hu,hk,fun z hz => ?_⟩
  rw [← eval_quadraticPoly]
  exact hp _ hz

theorem connected_iff (hh : HybridStraightening f K (quadraticPoly c) H.toOpenPartialHomeomorph) :
    IsConnected K ↔ c ∈ mandelbrotSet := by
  refine ⟨fun hk => mem_mandelbrotSet_iff.mpr (critical_mem (hh.toChart.connected hk)),fun hc => ?_⟩
  obtain ⟨g,hg⟩ := LeanLibrary.ExternalUniformization.exterior_chart hc
  have hh' := LeanLibrary.MilnorGeometry.connected_filled hg
  rw [← (marked hh).filled_image] at hh'
  have he : H.symm '' (H '' K) = K := by
    rw [image_image]
    simp
  rw [← he]
  exact hh'.image _ H.symm.continuous.continuousOn

/-- No degree, boundary, marking or connectedness hypothesis in addition
to the existing quadratic-like interface. -/
theorem quadratic_straightening (h : QuadraticLike f D V) :
    ∃ (c : ℂ) (H : ℂ ≃ₜ ℂ),
      PlaneQC H ∧
      HybridStraightening f (staysIn f D) (quadraticPoly c) H.toOpenPartialHomeomorph ∧
      Straightens f (staysIn f D) c H ∧
      (IsConnected (staysIn f D) ↔ c ∈ mandelbrotSet) := by
  obtain ⟨y,hy,hy'⟩ := quadratic_fiber h
  obtain ⟨_,_,hd,hq,hh⟩ := straightening h.1 hy hy' le_rfl
  obtain ⟨c,G,hG,hg⟩ := normalize hd hq hh
  exact ⟨c,G,hG,hg,marked hg,connected_iff hg⟩

/-- The parameter belongs to M. The uniqueness clause compares even
against local charts and includes equality on all of K. -/
theorem connected_straightening (h : QuadraticLike f D V) (hk : IsConnected (staysIn f D)) :
    ∃ (c : ℂ) (H : ℂ ≃ₜ ℂ), c ∈ mandelbrotSet ∧
      PlaneQC H ∧
      HybridStraightening f (staysIn f D) (quadraticPoly c) H.toOpenPartialHomeomorph ∧
      Straightens f (staysIn f D) c H ∧
      ∀ (c' : ℂ) (F : OpenPartialHomeomorph ℂ ℂ),
        HybridStraightening f (staysIn f D) (quadraticPoly c') F →
        c = c' ∧ EqOn H F (staysIn f D) := by
  obtain ⟨c,G,hG,hg,hm,he⟩ := quadratic_straightening h
  exact ⟨c,G,he.mp hk,hG,hg,hm,fun _ _ h' => quadratic_unique hk hg h'⟩

end LeanLibrary.Surgery
