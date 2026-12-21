module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Select
public import LeanLibrary.ComplexDynamics.ExteriorStability.Start
public import LeanLibrary.ComplexDynamics.ExteriorStability.Bound
public import LeanLibrary.ComplexDynamics.ExteriorStability.Equation
public import LeanLibrary.ComplexDynamics.ExteriorStability.Moving
public import LeanLibrary.ComplexDynamics.ExteriorStability.Upgrade
public import LeanLibrary.ComplexDynamics.ExteriorStability.Pole

public section
noncomputable section

namespace LeanLibrary.ExteriorStability

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

variable {F : ℕ → ℂ → ℂ} {g f : ℂ → ℂ} {a b : ℕ → ℂ} {c z : ℂ} {s : ℕ → ℕ}

theorem family_limit (hb : Tendsto b atTop (𝓝 c)) (h : ∀ n, ExternalSeries (b n) (F n))
    (hf : SeriesLimit F s f) : ExternalSeries c f :=
  ⟨hf.analytic,family_origin h hf,family_bound h hf,family_equation hb h hf⟩

theorem moving_series (hg : ExternalSeries c g) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ n, ExternalSeries (b n) (F n)) (ha : Tendsto a atTop (𝓝 z)) (hz : z ∈ unitBall) :
    Tendsto (fun n => F n (a n)) atTop (𝓝 (g z)) := by
  apply all_subsequences
  intro ns hns
  have hh := fun n => h (ns n)
  obtain ⟨v,G,hG⟩ := family_subsequence hh
  have he := unique_series hg (family_limit (hb.comp hns) hh hG)
  refine ⟨v,?_⟩
  rw [he hz]
  exact family_moving (F := fun n => F (ns n)) (s := v) (a := a ∘ ns) hG (ha.comp hns) hz

theorem moving_external (hg : ExternalSeries c g) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ n, ExternalSeries (b n) (F n)) (ha : Tendsto a atTop (𝓝 z)) (hz : z ∈ puncturedBall) :
    Tendsto (fun n => externalPoint (F n) (a n)) atTop (𝓝 (externalPoint g z)) :=
  moving_pole (moving_series hg hb h ha hz.1) ha hz

end LeanLibrary.ExteriorStability
