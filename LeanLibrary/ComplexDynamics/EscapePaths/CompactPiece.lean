module

public import LeanLibrary.ComplexDynamics.EscapePaths.Removal

public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Topology.ConnectedComponents

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

open TauCeti

/-- Cut a bounded component of a closed set out by a compact relatively
open neighbourhood. Other components may accumulate on it. -/
theorem compact_piece (hs : IsClosed S) (hx : u ∈ S)
    (hb : Bornology.IsBounded (connectedComponentIn S u)) :
    ∃ U : Set ℂ, IsOpen U ∧ u ∈ U ∧ IsCompact (S ∩ U) := by
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  let L := S ∩ closedBall 0 r
  have hc : IsCompact L := (isCompact_closedBall _ _).inter_left hs
  have hl : u ∈ L := ⟨hx,ball_subset_closedBall (hr (mem_connectedComponentIn hx))⟩
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hc
  let x : L := ⟨u,hl⟩
  let i : L → ℂ := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  have hh : connectedComponent x ⊆ i ⁻¹' ball 0 r := by
    have H : IsPreconnected (i '' connectedComponent x) := isPreconnected_connectedComponent.image i hi.continuousOn
    have hu : u ∈ i '' connectedComponent x := ⟨x,mem_connectedComponent,rfl⟩
    have hk : i '' connectedComponent x ⊆ S := image_subset_iff.mpr fun z _ => z.property.1
    exact image_subset_iff.mp ((H.subset_connectedComponentIn hu hk).trans hr)
  obtain ⟨T,ht,hm,hT⟩ := exists_isClopen_between_connectedComponent x
    (isOpen_ball.preimage hi) hh
  obtain ⟨U,ho,he⟩ := (isOpen_induced_iff (f := i)).mp ht.isOpen
  have hx' := hm mem_connectedComponent
  have hu : u ∈ U := show x ∈ i ⁻¹' U by rw [he]; exact hx'
  refine ⟨U ∩ ball 0 r,ho.inter isOpen_ball,⟨hu,hT hx'⟩,?_⟩
  have hf : S ∩ (U ∩ ball 0 r) = i '' T := by
    ext z
    constructor
    · rintro ⟨hs',hz,hz'⟩
      exact ⟨⟨z,hs',ball_subset_closedBall hz'⟩,by rw [← he]; exact hz,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property.1,show w ∈ i ⁻¹' U by rw [he]; exact hw,hT hw⟩
  rw [hf]
  exact ht.isClosed.isCompact.image hi

end LeanLibrary.EscapePaths
