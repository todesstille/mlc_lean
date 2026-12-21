module

public import LeanLibrary.ComplexDynamics.ParabolicRoots.Times
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Order
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Root
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Primitive
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Existence
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Label
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Identify
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Sets
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Satellite
public import LeanLibrary.ComplexDynamics.ParabolicRoots.RootSet
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Return

public section
noncomputable section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

variable {n m : ℕ} {S : Set ℂ} {c : ℂ}

theorem parabolic_positive (h : Parabolic n c) : 0 < n := by
  obtain ⟨p,k,z,hp,hk,rfl,_⟩ := h
  exact Nat.mul_pos hp hk

theorem formal_period_iff (hm : 0 < m) :
    (∃ z, UnitTime c z m) ↔ ∃ n, Parabolic n c ∧ n ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    exact unit_time_period hz
  · rintro ⟨n,⟨p,k,z,hp,_,rfl,he,hr⟩,hd⟩
    exact ⟨z,(unit_times hp he hr hm).mpr hd⟩

theorem least_return (h : Parabolic n c) :
    IsLeast {m : ℕ | ∃ z, UnitTime c z m} n := by
  refine ⟨(formal_period_iff (parabolic_positive h)).mpr ⟨n,h,dvd_refl _⟩,?_⟩
  rintro m ⟨z,hz⟩
  obtain ⟨d,hg,hd⟩ := unit_time_period hz
  rw [order_unique h hg]
  exact Nat.le_of_dvd hz.1 hd

theorem unique_root (h : IsComponent n S) : ∃! c, IsRoot n S c := by
  have hn := positive h
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨F,hF⟩ := extension hn ha
  refine ⟨F 1,⟨⟨a,ha,rfl⟩,boundary_image hF norm_one,parabolic_at_one hn hF⟩,?_⟩
  intro b hb
  exact (root_value hn hF hb.2.1 hb.2.2 (fun hp hr hl => root_label hp hr hl)).symm

theorem unique_root_component (h : Parabolic n c) : ∃! S, IsRoot n S c := by
  obtain ⟨S,hS⟩ := rooted_of_parabolic h (fun hp he hv => primitive_rooted hp he hv)
  obtain ⟨hs,hc⟩ := component_from_rooted hS
  refine ⟨S,⟨hs,hc,h⟩,?_⟩
  exact fun T ht => same_child ht.1 hs ht.2.1.1 hc.1

end LeanLibrary.ParabolicRoots
