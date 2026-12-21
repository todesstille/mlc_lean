module

public import LeanLibrary.ComplexDynamics.HighPotential.Pole
public import LeanLibrary.ComplexDynamics.HighPotential.Logarithm
public import LeanLibrary.ComplexDynamics.HighPotential.Uniform
public import LeanLibrary.ComplexDynamics.HighPotential.Error
public import LeanLibrary.ComplexDynamics.HighPotential.Double
public import LeanLibrary.ComplexDynamics.HighPotential.Vanish
public import LeanLibrary.ComplexDynamics.HighPotential.Exclude

public section
noncomputable section

namespace LeanLibrary.HighPotential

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

variable {c z : ℂ} {g : ℂ → ℂ}

theorem high_potential (h : HighSeries c g) (hz : z ∈ puncturedBall) :
    potential c (highPoint c g z) = targetHeight c z := by
  apply bounded_expansion (C := logCost c + Real.log 4)
  have he : ∀ᶠ n : ℕ in atTop, highIter c n z ∈ seedDisk :=
    (high_iter_zero c hz.1).eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/32))
  filter_upwards [he] with n hn
  rw [← error_expansion h hz n]
  have hw := step_domain c hz n
  obtain ⟨hl,hp⟩ := seed_pole h hn hw.2
  exact seed_error (seed_log hw.2 hl hp) (log_margin hl (h.bound _ hw.1))

theorem high_maps (h : HighSeries c g) :
    MapsTo (highPoint c g) puncturedBall (aboveCritical c) := by
  intro z hz
  change potential c 0 < potential c (highPoint c g z)
  rw [high_potential h hz]
  exact target_strict c hz

end LeanLibrary.HighPotential
