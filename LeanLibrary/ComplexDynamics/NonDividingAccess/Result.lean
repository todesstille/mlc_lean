module

public import LeanLibrary.ComplexDynamics.NonDividingAccess.Separate
public import LeanLibrary.ComplexDynamics.NonDividingAccess.Lift
public import LeanLibrary.ComplexDynamics.NonDividingAccess.Arc
public import LeanLibrary.ComplexDynamics.NonDividingAccess.Many
public import LeanLibrary.ComplexDynamics.NonDividingAccess.Distinct

public section
noncomputable section

namespace LeanLibrary.NonDividingAccess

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
open LeanLibrary.ConnectingSection
open LeanLibrary.DynamicalRays LeanLibrary.SectorCoordinates LeanLibrary.SectorProbe LeanLibrary.WindowPullback LeanLibrary.SectorExterior

theorem nondividing_access {K : Set ℂ} {f : ℂ → ℂ} {x w : ℂ}
    (h : OuterMap K f) (hw : ‖w‖ = 1) (he : RadialLimit (outerPoint K f) w x)
    (hs : ∀ v : ℂ, ‖v‖ = 1 → RadialLimit (outerPoint K f) v x → v = w) :
    IsConnected (K \ {x}) := by
  refine ⟨nonempty_punctured h.continuum x,?_⟩
  by_contra ht
  obtain ⟨A,B,ha,hb,hd,hi,hu,hv,hxa,hxb⟩ := disjoint_separation ht
  have hk := h.continuum.compact.isClosed
  obtain ⟨p,hp,hpa⟩ := side_meets_frontier hk ha hb hi hd hu hv (punctured_plane x)
  obtain ⟨q,hq,hqb⟩ := side_meets_frontier hk hb ha (by rw [union_comm]; exact hi)
    hd.symm hv hu (punctured_plane x)
  obtain ⟨u,y,hU,hy,hl⟩ := landing_in_open h hp ha hpa
  obtain ⟨v,z,hV,hz,hr⟩ := landing_in_open h hq hb hqb
  obtain ⟨a,rfl⟩ := polar_direction hw
  obtain ⟨b,hb',rfl⟩ := arc_lift hU (distinct_access (x := x) hl (fun e => hxa (e ▸ hy.2)) he)
  obtain ⟨d,hd',rfl⟩ := arc_lift hV (distinct_access (x := x) hr (fun e => hxb (e ▸ hz.2)) he)
  obtain ⟨C,hk',hc,h1,h2,h3,h4⟩ := arc_omitting hb' hd'
  obtain ⟨s,hsc,hl'⟩ := separating_access h ha hb hd hi hy.2 hz.2 hl hr hk' hc h1 h2 h3
  exact h4 (hs s (h3 s hsc) hl' ▸ hsc)

end LeanLibrary.NonDividingAccess
