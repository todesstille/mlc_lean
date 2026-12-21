module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Unit
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Lens
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Local
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Continuation
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Edge
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Unique
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Root
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Intrinsic
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Touch
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Primitive
public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Period

public section
noncomputable section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

variable {p q k : ℕ} {a b c l z : ℂ} {F G : ℂ → ℂ} {S : Set ℂ}

theorem branch_component (hp : 0 < p) (hl : ‖l‖ = 1) (hf : Branch p c z l F) :
    ∃ (a : ℂ) (G : ℂ → ℂ), a ∈ locus p ∧ Extends p a G ∧ G l = c ∧ F =ᶠ[𝓝 l] G := by
  obtain ⟨r, hr, hc, hm, he⟩ := slice_ball hf.analytic (branch_inside hp hf)
  obtain ⟨a, ha, hs⟩ := local_component hc hm (lens_point hl hr)
  obtain ⟨g, hg⟩ := extension hp ha
  have ht := continue_slice hl hf.analytic hg hr hs he
  exact ⟨a,g,ha,hg,ht.eq_of_nhds.symm.trans hf.base,ht⟩

theorem neutral_component (hp : 0 < p) (hl : ‖l‖ = 1) (he : Realizes p c l) :
    ∃ (a : ℂ) (F : ℂ → ℂ), a ∈ locus p ∧ Extends p a F ∧ F l = c := by
  obtain ⟨z,hz,hv⟩ := he
  obtain ⟨g,hg,_⟩ := exact_branch hp hz hv hl
  obtain ⟨a,f,ha,hf,hc,_⟩ := branch_component hp hl hg
  exact ⟨a,f,ha,hf,hc⟩

theorem neutral_unique (hp : 0 < p) (hl : ‖l‖ = 1) (he : Realizes p c l) :
    ∃! S, AtBoundary p c S := by
  obtain ⟨a,f,ha,hf,hc⟩ := neutral_component hp hl he
  have h : AtBoundary p c (region p a) :=
    ⟨a,ha,rfl,hc ▸ boundary_image hf hl⟩
  exact ⟨_,h,fun _ k => unique_boundary_set hp k h⟩

theorem satellite_root (hp : 0 < p) (hs : SatelliteMark p c z) :
    ∃! S, Rooted p c S := by
  obtain ⟨g,hg,_⟩ := satellite_branch hs
  obtain ⟨a,f,ha,hf,hc,_⟩ := branch_component hp norm_one hg
  have h : Rooted p c (region p a) := ⟨a,f,ha,rfl,hf,hc⟩
  exact ⟨_,h,fun _ k => unique_boundary_set hp (rooted_boundary k) (rooted_boundary h)⟩

/-- Each primitive multiplier different from one determines a unique child. -/
theorem unique_attachment (hp : 0 < p) (ha : a ∈ locus p) (hk : 1 < k)
    (hr : IsPrimitiveRoot l k) : ∃! S, Attached p k a l S := by
  obtain ⟨F,h⟩ := extension hp ha
  obtain ⟨hl,hn⟩ := unit_root hk hr
  obtain ⟨z,hz,hv⟩ := (regular_except_one h (l := l) (by simp [closedDisk, hl]) hn).2
  have hs : SatelliteMark (p*k) (F l) z := ⟨p,k,hp,hk,rfl,hz,by rwa [hv]⟩
  obtain ⟨S,hS,hu⟩ := satellite_root (Nat.mul_pos hp (Nat.zero_lt_of_lt hk)) hs
  exact ⟨S,⟨hr,hk,F,h,hS⟩,fun _ hT => hu _ (attached_intrinsic h hl hT)⟩

theorem attachment_intersection (hp : 0 < p) (h : Extends p a F)
    (hS : Attached p k a l S) : closure (region p a) ∩ closure S = {F l} := by
  obtain ⟨hl,_⟩ := unit_root hS.2.1 hS.1
  obtain ⟨b,g,_,rfl,hg,he⟩ := attached_intrinsic h hl hS
  have hlt : p < p*k := by simpa using Nat.mul_lt_mul_of_pos_left hS.2.1 hp
  rw [intersection_singleton hp hlt h hg (attached_touch h hg hl he), he]

theorem parent_exists (hs : SatelliteMark q c z) :
    ∃ (p k : ℕ) (a l : ℂ) (F : ℂ → ℂ), 0 < p ∧ 1 < k ∧ q = p*k ∧
      a ∈ locus p ∧ Extends p a F ∧ IsPrimitiveRoot l k ∧ F l = c := by
  obtain ⟨d,k,hd,hk,hq,hz,hr⟩ := hs
  obtain ⟨a,f,ha,hf,hc⟩ := neutral_component (c := c) hd (unit_root hk hr).1 ⟨z,hz,rfl⟩
  exact ⟨d,k,a,_,f,hd,hk,hq,ha,hf,hr,hc⟩

end LeanLibrary.SatelliteAttachment
