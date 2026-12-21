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

theorem high_open : IsOpen high ∧ high ⊆ petal := by
  -- BEGIN PROOF
  refine ⟨?_, fun z hz => le_of_lt (show 27/2 < height z from hz)⟩
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hh : 27/2 < height z := hz
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num [height] at hh
  have hd : ContinuousAt (fun w : ℂ => -w/2) z :=
    continuousAt_id.neg.div_const 2
  have hi := hd.inv₀ (div_ne_zero (neg_ne_zero.mpr hn) (by norm_num : (2 : ℂ) ≠ 0))
  have hc : ContinuousAt height z := Complex.continuous_re.continuousAt.comp hi
  exact hc (isOpen_Ioi.mem_nhds hh)
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
