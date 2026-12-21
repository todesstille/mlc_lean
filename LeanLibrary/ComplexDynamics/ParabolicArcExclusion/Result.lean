module

public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Trap
public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Separation
public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Equality
public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Back
public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Tolerance
public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Distinct

public section
noncomputable section

namespace LeanLibrary.ParabolicArcExclusion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission
open LeanLibrary.InverseArc
open LeanLibrary.ThinArcLimit

variable {c a : ℂ} {m : ℕ}

theorem parabolic_excludes (h : UnitReturn c a m) : thinExcluded c := by
  obtain ⟨U,ht⟩ := isolated_cycle h
  obtain ⟨R,hr,hf⟩ := separated_away h ht.domain ht.covers
  obtain ⟨δ,hd,hg⟩ := finite_gap ht.finite
  obtain ⟨r,hy,hi⟩ := no_near_opposites (no_critical_on_boundary h)
  obtain ⟨η,hη,hh⟩ := thin_tolerance hr hd hy
  refine ⟨η,hη,?_⟩
  intro ε _ he x y S b d hw
  obtain ⟨ha,hb,hc⟩ := hh ε he
  have hx := eventual_in_cycle ht hw.start (orbit_enters hw hr ha hf)
  have hz := eventual_in_cycle ht hw.finish (orbit_enters (thin_reverse hw) hr ha hf)
  obtain ⟨n,hn⟩ := equality_late hg hb (limit_close hw) hx hz
  exact thin_distinct hw (equality_back hw.start hi hc (limit_close hw) n hn)

end LeanLibrary.ParabolicArcExclusion
