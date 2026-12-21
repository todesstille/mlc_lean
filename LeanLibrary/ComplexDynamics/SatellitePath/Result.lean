module

public import LeanLibrary.ComplexDynamics.SatellitePath.Regular
public import LeanLibrary.ComplexDynamics.SatellitePath.Child
public import LeanLibrary.ComplexDynamics.SatellitePath.Rate
public import LeanLibrary.ComplexDynamics.SatellitePath.Composition
public import LeanLibrary.ComplexDynamics.SatellitePath.Inward
public import LeanLibrary.ComplexDynamics.SatellitePath.Branch

public section
noncomputable section

namespace LeanLibrary.SatellitePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath

theorem satellite_entry {p q : ℕ} {c x : ℂ} (hp : 0 < p) (hq : 1 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hr : IsPrimitiveRoot (value p (c,x)) q) :
    RadialEntry (p*q) q c x := by
  obtain ⟨g,b,hg⟩ := parent_mark hp hq hm rfl hr
  obtain ⟨G,J,hG,hk⟩ := regular_child hp hq hm rfl hr
  have hf := branch_parametrizes hg
  have hd := branch_ratio hp hq hm rfl hr hf hG
  have hv := child_rate (F := fun w => c + g w) (l := value p (c,x)) hk (coordinate_product hk) hd
  obtain ⟨h0,h1,he⟩ := child_composition (F := fun w => c + g w) (l := value p (c,x)) hf.analytic hk (match_value (F := fun w => c + g w) (l := value p (c,x)) hf hG) hv
  obtain ⟨ht,hi⟩ := child_inward hq h0 h1
  have hs := radial_return hp (Nat.zero_lt_of_lt hq) hr hg
  exact ⟨_,_,hs,enter_via_inverse hs.positive hG ht hi he⟩

end LeanLibrary.SatellitePath
