module

public import LeanLibrary.ComplexDynamics.ParabolicTails.EndCluster
public import LeanLibrary.ComplexDynamics.ParabolicTails.TwoEnds
public import LeanLibrary.ComplexDynamics.ParabolicTails.Depths
public import LeanLibrary.ComplexDynamics.ParabolicTails.Distances
public import LeanLibrary.ComplexDynamics.ParabolicTails.Images
public import LeanLibrary.ComplexDynamics.ParabolicTails.Package

public section
noncomputable section

namespace LeanLibrary.ParabolicTails

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit

variable {g : ℂ → ℂ} {c a : ℂ} {m : ℕ}

theorem tails_of_exclusion (h : ExternalSeries c g) (hn : thinExcluded c) : uniformTails g := by
  obtain ⟨η,hη,hf⟩ := hn
  by_contra hb
  obtain ⟨ε,T,u,t,s,he,hl,ht,ha⟩ := bad_sequence hb hη
  obtain ⟨hi,hj⟩ := two_depths ht ha
  have hx := end_cluster h (u := u) (fun i => (ha i).unit) (fun i => (ha i).pos) hi
  obtain ⟨x,hx',y,hy',r,hr,hb',hd⟩ := two_ends (s := s) hx
    (fun j hm => end_cluster h (u := u ∘ j) (t := s ∘ j) (fun i => (ha (j i)).unit)
      (fun i => (ha (j i)).pos.trans_le (ha (j i)).order) (hj.comp hm.tendsto_atTop))
  have hg := distance_gap (ε := ε) hb' hd (fun i => (ha (r i)).bad)
  exact hf ε he hl x y _ _ _ (thin_package h he hx' hy' ha hr hb' hd hg (eventual_images h he ht ha))

theorem parabolic_tails (h : ExternalSeries c g) (hu : UnitReturn c a m) : uniformTails g :=
  tails_of_exclusion h (parabolic_excludes hu)

end LeanLibrary.ParabolicTails
