module

public import LeanLibrary.ComplexDynamics.ParabolicTails.Defs

public section

namespace LeanLibrary.ParabolicTails

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit

theorem thin_package {g : ℂ → ℂ} {c x y : ℂ} {ε : ℝ} {t s T : ℕ → ℝ} {u : ℕ → ℂ} {r : ℕ → ℕ}
    (h : ExternalSeries c g) (he : 0 < ε) (hx : x ∈ juliaBoundary c) (hy : y ∈ juliaBoundary c)
    (ha : ∀ i, FirstArc g ε (T i) (u i) (t i) (s i)) (hr : StrictMono r)
    (hb : Tendsto (endSequence g u t ∘ r) atTop (𝓝 x))
    (hd : Tendsto (endSequence g u s ∘ r) atTop (𝓝 y)) (hg : ε ≤ dist x y)
    (hi : ∀ k : ℕ, ∀ᶠ i in atTop, smallImages c (rayArc g (u i) (t i) (s i)) k ε) :
    ThinArcs c x y ε (fun i => rayArc g (u (r i)) (t (r i)) (s (r i)))
      (endSequence g u t ∘ r) (endSequence g u s ∘ r) := by
  -- BEGIN PROOF
  have hArc (i : ℕ) := arc_connected h (ha (r i)).unit (ha (r i)).pos (ha (r i)).order
  exact ⟨he, hx, hy, hg, fun i => (hArc i).1, fun i => (hArc i).2.1, fun i => (hArc i).2.2,
    hb, hd, fun k => hr.tendsto_atTop.eventually (hi k)⟩
  -- END PROOF

end LeanLibrary.ParabolicTails
