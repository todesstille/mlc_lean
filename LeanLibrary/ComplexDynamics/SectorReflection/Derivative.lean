module

public import LeanLibrary.ComplexDynamics.SectorReflection.Defs

public section

namespace LeanLibrary.SectorReflection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

theorem has_mirror {f : ℂ → ℂ} {z d : ℂ} (hd : HasDerivAt f d z)
    (ht : Tendsto (fun w : ℂ => conj w) (𝓝[≠] (conj z)) (𝓝[≠] z))
    (hs : ∀ w : ℂ, slope (mirror f) (conj z) w = conj (slope f z (conj w))) :
    HasDerivAt (mirror f) (conj d) (conj z) := by
  -- BEGIN PROOF
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc : Tendsto (fun w : ℂ ↦ conj w) (𝓝 d) (𝓝 (conj d)) :=
    Complex.continuous_conj.continuousAt
  have hlim := hc.comp ((hasDerivAt_iff_tendsto_slope.mp hd).comp ht)
  exact hlim.congr' (Eventually.of_forall (fun w ↦ (hs w).symm))
  -- END PROOF

end LeanLibrary.SectorReflection
