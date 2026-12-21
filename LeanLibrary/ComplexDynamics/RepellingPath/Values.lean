module

public import LeanLibrary.ComplexDynamics.RepellingPath.Defs

public section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem real_path_values {n q : ℕ} {c x : ℂ} {P Z : ℂ → ℂ} (h : RepellingApproach n q c x P Z) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ interior mandelbrotSet ∧
      (quadraticMap (P t))^[n] (Z t) = Z t ∧
      deriv ((quadraticMap (P t))^[n]) (Z t) = (1+(t:ℂ))^q := by
  -- BEGIN PROOF
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h.enters, ht.eventually h.realizes] with t ht' hval
  exact ⟨locus_interior n ht', hval⟩
  -- END PROOF

end LeanLibrary.RepellingPath
