module

public import LeanLibrary.ComplexDynamics.HighStability.Radius
public import LeanLibrary.ComplexDynamics.HighStability.Scale
public import LeanLibrary.ComplexDynamics.HighStability.Origin
public import LeanLibrary.ComplexDynamics.HighStability.Moving
public import LeanLibrary.ComplexDynamics.HighStability.Equation
public import LeanLibrary.ComplexDynamics.HighStability.Joint

public section
noncomputable section

namespace LeanLibrary.HighStability

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization

variable {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a b : ℕ → ℂ} {c z : ℂ} {s : ℕ → ℕ}

theorem high_family_limit (hb : Tendsto b atTop (𝓝 c)) (h : ∀ n, HighSeries (b n) (F n))
    (hl : SeriesLimit F s g) : HighSeries c g := by
  refine ⟨hl.analytic, limit_at_zero h hl, bounded_limit (fun n => (h n).bound) hl, ?_⟩
  intro z hz
  exact high_family_equation h hl hz
    (moving_step hl hz (((step_continuous z).tendsto c).comp hb))
    ((scaled_continuous.tendsto c).comp hb)

theorem basin_moving (hb : Tendsto b atTop (𝓝 c))
    (ha : Tendsto a atTop (𝓝 z)) (hz : z ∈ unitBall) :
    Tendsto (fun n => basinSeries (b n) (a n)) atTop (𝓝 (basinSeries c z)) := by
  apply all_subsequences
  intro ns hns
  let G := fun n => basinSeries (b (ns n))
  have hh : ∀ n, HighSeries ((b ∘ ns) n) (G n) := fun _ => basin_series _
  obtain ⟨v,f,hf⟩ := bounded_subsequence (F := G) (fun n => (hh n).analytic) (fun n => (hh n).bound)
  have he := high_unique (basin_series c) (high_family_limit (hb.comp hns) hh hf)
  refine ⟨v,?_⟩
  rw [he hz]
  exact family_moving (F := G) (s := v) (a := a ∘ ns) hf (ha.comp hns) hz

theorem basin_continuous (p : ℂ × ℂ) (hp : p.2 ∈ unitBall) :
    ContinuousAt (fun q : ℂ × ℂ => basinSeries q.1 q.2) p :=
  joint_from_sequences (f := basinSeries) (fun hb ha hz => basin_moving hb ha hz) p hp

end LeanLibrary.HighStability
