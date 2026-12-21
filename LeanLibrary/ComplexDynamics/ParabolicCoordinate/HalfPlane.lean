module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem half_plane_coordinate {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ (infinityMap h) (rightPlane outerRadius))
    (hb : ∀ w : ℂ, outerRadius < w.re →
      ‖infinityMap h w - w - 1‖ ≤ errInf * w.re ^ (-(1:ℝ))) :
    ∃ R Φ, Straight h R Φ := by
  -- BEGIN PROOF
  obtain ⟨R, Φ, hR, ha, hc, hder⟩ :=
    Dynamics.exists_isAbelFatouCoordOn_halfPlane (R₀ := outerRadius) (M := errInf)
      (ε := 1) (by norm_num [outerRadius]) (by norm_num [errInf]) (by norm_num) hd hb
  exact ⟨R, Φ, ⟨hR, ha, hc, hder⟩⟩
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
