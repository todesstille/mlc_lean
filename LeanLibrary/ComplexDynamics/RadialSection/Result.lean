module

public import LeanLibrary.ComplexDynamics.RadialSection.Open
public import LeanLibrary.ComplexDynamics.RadialSection.Crossing
public import LeanLibrary.ComplexDynamics.RadialSection.Start
public import LeanLibrary.ComplexDynamics.RadialSection.Bounds
public import LeanLibrary.ComplexDynamics.RadialSection.Ordered
public import LeanLibrary.ComplexDynamics.RadialSection.Compact

public section
noncomputable section

namespace LeanLibrary.RadialSection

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
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding
open LeanLibrary.SafeCaps

theorem graph_bijective {T : Set (ℂ × ℝ)} {E : ℂ → ℂ} {C W : Set ℂ} {r : ℝ}
    (hi : T ⊆ capFamily E W r) (ht : T.Finite) (hr : 0 < r)
    (hu : ∀ u ∈ C, ‖u‖ = 1) (hm : C ⊆ capUnion T) :
    BijOn Prod.fst (capGraph T C) C := by
  have ho := cap_union_open T
  refine ⟨fun _ h => h.1.1,?_,?_⟩
  · rintro ⟨u,s⟩ hs ⟨v,t⟩ hv he
    change u = v at he
    subst v
    have hh := hu u hs.1.1
    have hf := hm hs.1.1
    have hp := hr.trans (cap_graph_point hi ht ho hh hf hs.1.2 hs.2).1
    have hq := hr.trans (cap_graph_point hi ht ho hh hf hv.1.2 hv.2).1
    have heq : s = t := le_antisymm (cap_graph_order hi ht ho hh hq hs.1.2.2 hv.2 hs.2)
      (cap_graph_order hi ht ho hh hp hv.1.2.2 hs.2 hv.2)
    rw [heq]
  · intro u hc
    obtain ⟨s,hs,hb⟩ := cap_crossing (hm hc) (caps_exclude_zero hi hr)
    exact ⟨(u,s),⟨⟨hc,hs⟩,hb⟩,rfl⟩

end LeanLibrary.RadialSection
