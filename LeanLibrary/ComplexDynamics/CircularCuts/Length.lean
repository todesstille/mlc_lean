module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

namespace LeanLibrary.CircularCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea

theorem arc_chord {F : ℂ → ℂ} {r t a b : ℝ} {u : ℂ}
    (ho : IsOpen (outerBand r)) (hf : DifferentiableOn ℂ F (outerBand r))
    (ht : 0 < t) (hab : a ≤ b)
    (hm : MapsTo (circleMap u t) (Icc a b) (capArc u t)) (hi : capArc u t ⊆ outerBand r) :
    ENNReal.ofReal (dist (F (circleMap u t a)) (F (circleMap u t b))) ≤
      circleImageLength F (outerBand r) u t := by
  -- BEGIN PROOF
  exact TauCeti.ofReal_dist_le_circleImageLength ho hf u ht hab
    (fun _ hz => hi (hm hz)) (fun _ hz => hi (hm hz))
  -- END PROOF

end LeanLibrary.CircularCuts
