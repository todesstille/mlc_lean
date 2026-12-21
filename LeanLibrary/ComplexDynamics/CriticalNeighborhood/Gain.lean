module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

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

theorem quad_identity {z : ℂ} (hn : z ≠ 0) (hd : 1 + (27/16:ℂ)*z ≠ 0) :
    height (Qzero z) - height z = ((27/8:ℂ) / (1 + (27/16:ℂ)*z)).re := by
  -- BEGIN PROOF
  have he : Qzero z = z * (1 + (27 / 16 : ℂ) * z) := by unfold Qzero; ring
  unfold height
  rw [← Complex.sub_re, he]
  apply congrArg Complex.re
  let t : ℂ := 1 + (27 / 16 : ℂ) * z
  have ht : t ≠ 0 := hd
  change (-(z * t) / 2)⁻¹ - (-z / 2)⁻¹ = (27 / 8 : ℂ) / t
  field_simp [hn, ht]
  dsimp only [t]
  ring
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
