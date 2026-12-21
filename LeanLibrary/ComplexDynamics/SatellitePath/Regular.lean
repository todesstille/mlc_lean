module

public import LeanLibrary.ComplexDynamics.SatellitePath.Defs

public section

namespace LeanLibrary.SatellitePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath

theorem parent_mark {p q : ℕ} {c x l : ℂ} (hp : 0 < p) (hq : 1 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hv : value p (c,x) = l) (hr : IsPrimitiveRoot l q) :
    ∃ g b, Parametrizes c x p l g b := by
  -- BEGIN PROOF
  have he : deriv ((quadraticMap c)^[p]) x = l := hv
  have hn := (LeanLibrary.SatelliteAttachment.unit_root hq hr).1
  obtain ⟨g, b, hg, _, _⟩ := nonrepelling_parameter hp hm (by rw [he, hn])
  rw [he] at hg
  exact ⟨g, b, hg⟩
  -- END PROOF

end LeanLibrary.SatellitePath
