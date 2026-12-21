module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Defs

public section

namespace LeanLibrary.ExternalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization

theorem coord_square {g : ℂ → ℂ} {c w : ℂ} (h : ExteriorChart c g)
    (hi : InvOn (diskCoord g) (externalPoint g) puncturedBall (outside c))
    (hm : MapsTo (diskCoord g) (outside c) puncturedBall) (hw : w ∈ outside c) :
    diskCoord g (quadraticMap c w) = diskCoord g w ^ 2 := by
  -- BEGIN PROOF
  have hb := boettcher_equation h.toExternalSeries (hm hw)
  have he : externalPoint g (diskCoord g w) = w := hi.2 hw
  rw [he] at hb
  rw [hb]
  exact hi.1 (punctured_square (hm hw))
  -- END PROOF

end LeanLibrary.ExternalCoordinate
