module

public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Distance
public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Schwarz
public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Vanish
public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Pair
public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Connected

public section
noncomputable section

namespace LeanLibrary.ImmediateCriticalValue

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback

theorem immediate_critical_value {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n)
    (hn : 0 < n) {A : Set ℂ} (h : WholeRegion c A) (ha : C.petal ⊆ A) : c ∈ A := by
  by_contra hb
  obtain ⟨M,hm,hM⟩ := region_bound h
  obtain ⟨w,hw,hv⟩ := neighbor_fixed C
  apply chart_separation C hn hw
  apply dist_forces_equal hm
  intro k hk
  obtain ⟨hi,hd⟩ := chart_disk_pair C hw k
  exact lift_contraction (chart_through C h hb ha k) hm (fun _ hx _ hy => region_distance hM hx hy)
    hw hv hk hi hd

end LeanLibrary.ImmediateCriticalValue
