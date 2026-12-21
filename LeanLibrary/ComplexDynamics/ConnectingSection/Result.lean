module

public import LeanLibrary.ComplexDynamics.ConnectingSection.Connected
public import LeanLibrary.ComplexDynamics.ConnectingSection.Image
public import LeanLibrary.ComplexDynamics.ConnectingSection.Property
public import LeanLibrary.ComplexDynamics.ConnectingSection.Endpoint
public import LeanLibrary.ComplexDynamics.ConnectingSection.NoSplit
public import LeanLibrary.ComplexDynamics.ConnectingSection.Interval

public section
noncomputable section

namespace LeanLibrary.ConnectingSection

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
open LeanLibrary.RadialSection

theorem separating_access {K A B C : Set ℂ} {f : ℂ → ℂ} {u v x y z : ℂ}
    (h : OuterMap K f) (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hi : K \ {x} ⊆ A ∪ B) (hy : y ∈ A) (hz : z ∈ B)
    (hl : RadialLimit (outerPoint K f) u y) (hr : RadialLimit (outerPoint K f) v z)
    (hk : IsCompact C) (hc : IsConnected C) (hu : u ∈ C) (hv : v ∈ C)
    (hs : ∀ w ∈ C, ‖w‖ = 1) :
    ∃ w ∈ C, RadialLimit (outerPoint K f) w x := by
  by_contra! hn
  obtain ⟨r,hp,ht,hu',hv'⟩ := two_radial_tails ha hb hy hz hl hr
  obtain ⟨T,hd',hf,hm⟩ := cover_by_caps h (ha.union hb) hi ht hk hs hn
  have hg := graph_connected (graph_compact hk T) hc (graph_bijective hd' hf hp hs hm)
  obtain ⟨he,hj⟩ := section_properties hd' hf hs hm
  exact section_no_split (section_connected hg)
    ((point_analytic h).continuousOn.mono (he.trans (band_punctured hp))) hj ha hb hd
    (section_at hd' hf hp hs hm hu) (section_at hd' hf hp hs hm hv) hu' hv'

end LeanLibrary.ConnectingSection
