module

public import LeanLibrary.ComplexDynamics.CircularCuts.Radial
public import LeanLibrary.ComplexDynamics.CircularCuts.Inside
public import LeanLibrary.ComplexDynamics.CircularCuts.Order
public import LeanLibrary.ComplexDynamics.CircularCuts.Joined
public import LeanLibrary.ComplexDynamics.CircularCuts.Length
public import LeanLibrary.ComplexDynamics.CircularCuts.Open

public section
noncomputable section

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

variable {u : ℂ} {r t : ℝ}

theorem cap_preconnected (u : ℂ) (ht : 0 < t) : IsPreconnected (capArc u t) :=
  arc_preconnected (u := u) (t := t) (fun _ hz _ hw => ordered_arc ht hz hw)

theorem chord_bound {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (outerBand r))
    (hu : ‖u‖ = 1) (ht : 0 < t) (hs : t < 1-r)
    {z w : ℂ} (hz : z ∈ capArc u t) (hw : w ∈ capArc u t) :
    ENNReal.ofReal (dist (F z) (F w)) ≤ circleImageLength F (outerBand r) u t := by
  obtain ⟨a,b,hab,hm,he⟩ := ordered_arc ht hz hw
  have hb := arc_chord (open_band r) hf ht hab hm (arc_band hu hs)
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hb
  · rw [dist_comm]
    exact hb

end LeanLibrary.CircularCuts
