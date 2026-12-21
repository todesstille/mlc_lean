module

public import LeanLibrary.ComplexDynamics.FirstArcImages.Change
public import LeanLibrary.ComplexDynamics.FirstArcImages.Depth
public import LeanLibrary.ComplexDynamics.FirstArcImages.ClipChange
public import LeanLibrary.ComplexDynamics.FirstArcImages.Five
public import LeanLibrary.ComplexDynamics.FirstArcImages.BandAll
public import LeanLibrary.ComplexDynamics.FirstArcImages.ArcConnected
public import LeanLibrary.ComplexDynamics.FirstArcImages.ArcFormula

public section
noncomputable section

namespace LeanLibrary.FirstArcImages

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation

variable {g : ℂ → ℂ} {c u : ℂ} {ε t s T : ℝ}

theorem first_images (h : ExternalSeries c g) (he : 0 < ε) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u t s}, FirstArc g ε T u t s → T < B →
      smallImages c (rayArc g u t s) k ε := by
  obtain ⟨B,hB,hb⟩ := uniform_height h he (max 2 ((2:ℝ)^k))
  refine ⟨B,hB,?_⟩
  intro T u t s ha ht
  apply arc_formula h ha.unit ha.pos
  intro w hw a h1 b h2
  have hp := ha.pos.trans_le h1.1
  have hq := ha.pos.trans_le h2.1
  have hA := hb a hp (h1.2.trans_lt (ha.bound.trans ht))
  have hC := hb b hq (h2.2.trans_lt (ha.bound.trans ht))
  exact five_distances
    (short_change hA hw hp (fixed_ratio k hp).1 (fixed_ratio k hp).2)
    (clip_change hA (le_max_left _ _) hw hp h1.2)
    (clipped_pair ha he hw h1 h2)
    (clip_change hC (le_max_left _ _) hw hq h2.2)
    (short_change hC hw hq (fixed_ratio k hq).1 (fixed_ratio k hq).2)

end LeanLibrary.FirstArcImages
