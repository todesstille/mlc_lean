module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Julia
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Approach
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Lift
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Sequence
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Germ
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Marked

public section
noncomputable section

namespace LeanLibrary.QuadraticRigidity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits

variable {c x : ℂ} {H : ℂ → ℂ} {U : Set ℂ} {m : ℕ}

theorem fixes_boundary (hc : c ∈ mandelbrotSet) (p : GermData c U H)
    (hx : x ∈ juliaBoundary c) : H x = x := by
  obtain ⟨g,hg⟩ := exterior_chart hc
  obtain ⟨T,hj⟩ := transported_collar hc hg p
  obtain ⟨L,hd⟩ := exact_doubling hj
  obtain ⟨hi,b,hb,hl⟩ := boundary_approach hx
  have ha := lift_approach hg hi hb hl
  have he := lift_limit hg hb hl
  obtain ⟨hh,ho⟩ := eventual_preservation hg p hi ha he
  exact fixed_of_approach hg hj hd ha ho he hh

theorem fixes_julia (hc : c ∈ mandelbrotSet) (p : GermData c U H) :
    EqOn H id (Dynamics.juliaSet (quadraticMap c)) := by
  rw [← boundary_eq_julia]
  exact fun _ hx => fixes_boundary hc p hx

theorem fixes_repelling (hc : c ∈ mandelbrotSet) (p : GermData c U H)
    (hm : 0 < m) (hp : IsPeriodicPt (quadraticMap c) m x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m]) x‖) : H x = x :=
  fixes_julia hc p (repelling_in_julia hm hp hr)

end LeanLibrary.QuadraticRigidity
