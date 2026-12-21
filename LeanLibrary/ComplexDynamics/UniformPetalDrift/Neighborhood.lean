module

public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Defs

public section

namespace LeanLibrary.UniformPetalDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet

theorem two_estimates {n q : ℕ} {c x A : ℂ} {P Z : ℂ → ℂ} (h : MovingReturn n q c x P Z)
    (hs : ∀ᶠ v in 𝓝 (0:ℂ), ‖jumpMap n q P Z (0,v) - q * petalMonomial q A v‖ ≤
      (1/16:ℝ)*‖petalMonomial q A v‖) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 0,
      movingMap n P Z z.1 z.2 = z.2 * movingFactor n P Z z ∧
      ‖jumpMap n q P Z z - jumpMap n q P Z (0,z.2) - (q:ℂ)^2*z.1‖ ≤ (1/16:ℝ)*‖z.1‖ ∧
      ‖jumpMap n q P Z (0,z.2) - q * petalMonomial q A z.2‖ ≤
        (1/16:ℝ)*‖petalMonomial q A z.2‖ := by
  -- BEGIN PROOF
  have ht : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) :=
    continuous_fst.tendsto 0
  have hv : Tendsto Prod.snd (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) :=
    continuous_snd.tendsto 0
  filter_upwards [ht.eventually (secant_germ h).2.2.2, time_jet h (by norm_num : (0 : ℝ) < 1 / 16),
    hv.eventually hs] with z hfactor htime hspace
  exact ⟨hfactor z.2, htime, hspace⟩
  -- END PROOF

end LeanLibrary.UniformPetalDrift
