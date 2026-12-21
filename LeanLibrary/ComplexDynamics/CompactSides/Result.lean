module

public import LeanLibrary.ComplexDynamics.CompactSides.Point
public import LeanLibrary.ComplexDynamics.CompactSides.Image
public import LeanLibrary.ComplexDynamics.CompactSides.Lift
public import LeanLibrary.ComplexDynamics.CompactSides.Avoid
public import LeanLibrary.ComplexDynamics.CompactSides.Intersect
public import LeanLibrary.ComplexDynamics.CompactSides.Finite

public section
noncomputable section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K F : Set X} {x y : X}

theorem piece_excludes (hk : IsCompact K) (hx : x ∈ K)
    (hn : y ∉ connectedComponentIn K x) :
    ∃ V : Set X, ClosedPiece K V ∧ x ∈ V ∧ y ∉ V := by
  by_cases hy : y ∈ K
  · letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
    obtain ⟨V,hv,hx',hy'⟩ := clopen_separates (outside_component hx hy hn)
    exact ⟨_,closed_piece_image hk hv,⟨_,hx',rfl⟩,image_avoids hy hy'⟩
  exact ⟨K,⟨Subset.rfl,hk.isClosed,by simp⟩,hx,hy⟩

theorem piece_excludes_finite (hk : IsCompact K) (hf : F.Finite) (hx : x ∈ K)
    (hn : Disjoint (connectedComponentIn K x) F) :
    ∃ V : Set X, ClosedPiece K V ∧ x ∈ V ∧ Disjoint V F :=
  pieces_avoid hk hf hx (fun _ hy => piece_excludes hk hx
    (fun hw => Set.disjoint_left.mp hn hw hy)) (fun _ _ => piece_inter)

end LeanLibrary.CompactSides
