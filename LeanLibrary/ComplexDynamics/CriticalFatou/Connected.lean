module

public import LeanLibrary.ComplexDynamics.CriticalFatou.Defs

public section

namespace LeanLibrary.CriticalFatou

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation

theorem petal_connected (he : petal = (fun w : ℂ => -2 * w⁻¹) '' {w : ℂ | 27/2 ≤ w.re}) :
    IsPreconnected petal := by
  -- BEGIN PROOF
  rw [he]
  refine (convex_halfSpace_re_ge (27 / 2)).isPreconnected.image _ ?_
  have hi : ContinuousOn (fun w : ℂ => w⁻¹) {w : ℂ | 27 / 2 ≤ w.re} := by
    apply continuousOn_id.inv₀
    intro w hw hzero
    change (27 : ℝ) / 2 ≤ w.re at hw
    have hz : w = 0 := hzero
    rw [hz, zero_re] at hw
    norm_num at hw
  exact continuousOn_const.mul hi
  -- END PROOF

end LeanLibrary.CriticalFatou
