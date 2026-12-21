module

public import LeanLibrary.ComplexDynamics.PolygonTruncation.NullLines

/-! PolygonTruncation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PolygonTruncation

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

open LeanLibrary.TrapezoidGreen

variable {D : ℂ → ℂ} {Ω : Opens ℂ} {K : Set ℂ} {u : ℕ → ℂ → ℂ}

open LeanLibrary.TrapezoidTransport

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon LeanLibrary.SheetRayFormula
open LeanLibrary.ModelLayers LeanLibrary.NegligibleSeams
variable {n m : ℕ}

def outline (H : ℂ → ℂ) (n : ℕ) :=
  boundary H 1 0 (1/16) (1/8) + boundary H (-1) (1/2) (level n) (1/16)

theorem closed_formula (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hf : Continuous F) (hg : HasWeakConjWirtingerDerivOn volume ⊤ F G)
    (h : Valid d l a b) (hs : trapezoid d l a b ⊆ slit) :
    boundary (pull F D) d l a b = 2*I*∫ z in D '' trapezoid d l a b, G z := by
  rw [weak h (ha.mono hs) (hi.mono (interior_subset.trans hs)) (subset_univ _)
    hf.continuousOn hg, setIntegral_congr_set (transport ha hs interior_subset (closed_open ..))]

theorem formula (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hf : Continuous F) (hg : HasWeakConjWirtingerDerivOn volume ⊤ F G)
    (hint : IntegrableOn G (D '' cut n)) :
    outline (pull F D) n = 2*I*∫ z in D '' cut n, G z := by
  have hm : MeasurableSet (D '' cone n) :=
    ((compact ..).image_of_continuousOn (ha.continuousOn.mono (cone_slit n))).measurableSet
  rw [outline,closed_formula ha hi hf hg shoulder_valid shoulder_slit,
    closed_formula ha hi hf hg (cone_valid n) (cone_slit n),cut,image_union,
    setIntegral_union₀ (joint ha hi n) hm.nullMeasurableSet
      (hint.mono_set (image_mono subset_union_left)) (hint.mono_set (image_mono subset_union_right)),
    mul_add]
  rfl

/-- No regularity is imposed on the two maps at the limiting vertex. -/
theorem limit (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hf : Continuous F) (hg : HasWeakConjWirtingerDerivOn volume ⊤ F G)
    (hint : IntegrableOn G (D '' polygon)) :
    Tendsto (outline (pull F D)) atTop (𝓝 (2*I*∫ z in D '' polygon, G z)) := by
  have he : (⋃ n, D '' cut n) =ᵐ[volume] D '' polygon := by
    rw [← image_iUnion]
    exact transport ha (iUnion_subset cut_slit) covered full
  have hc := hint.congr_set_ae he
  have hm (n) : MeasurableSet (D '' cut n) := by
    have hh : IsCompact (cut n) := (compact ..).union (compact ..)
    exact (hh.image_of_continuousOn (ha.continuousOn.mono (cut_slit n))).measurableSet
  have ht := tendsto_setIntegral_of_monotone hm (fun i j h => image_mono (growing h)) hc
  rw [← setIntegral_congr_set he]
  exact (ht.const_mul (2*I)).congr (fun n =>
    (formula (n:=n) ha hi hf hg (hc.mono_set (subset_iUnion (fun j => D '' cut j) n))).symm)

end LeanLibrary.PolygonTruncation
