module

public import LeanLibrary.ComplexDynamics.ReturnSecants.Defs

public section

namespace LeanLibrary.ReturnSecants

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

theorem map_factor {P Z : ℂ → ℂ} {n q : ℕ} {c x : ℂ}
    (h : MovingReturn n q c x P Z)
    (hd : ∀ t y z, (quadraticMap (P t))^[n] y - (quadraticMap (P t))^[n] z =
      (y-z) * orbitSecant n (P t) y z) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ v, movingMap n P Z t v = v * movingFactor n P Z (t,v) := by
  -- BEGIN PROOF
  filter_upwards [h.realizes] with t ht
  intro v
  have he := hd t (Z t + v) (Z t)
  rw [ht.1, add_sub_cancel_left] at he
  exact he
  -- END PROOF

end LeanLibrary.ReturnSecants
