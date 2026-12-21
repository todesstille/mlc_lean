module

public import LeanLibrary.ComplexDynamics.EscapePaths.CompactPiece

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

theorem target_open : IsOpenMap target := by
  have hm := (Homeomorph.mulLeft₀ kappa kappa_size.2.2).isOpenMap
  exact Complex.isOpenMap_exp.comp (hm.comp (Homeomorph.neg ℂ).isOpenMap)

theorem target_cont : Continuous target :=
  continuous_iff_continuousAt.mpr fun z => (target_analytic z).continuousAt

/-- An open piece of the logarithmic obstacle cannot have compact
closure within the obstacle and be relatively closed: its projection
would split the connected obstacle off from 0. -/
theorem compact_gap (h : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (ho : IsOpen S) (hc : IsCompact K) (hk : K ⊆ S) (he : target ⁻¹' D ∩ S ⊆ K) :
    S ⊆ target ⁻¹' Dᶜ := by
  intro z hz hD
  have hh : D ⊆ target '' S ∪ (target '' K)ᶜ := by
    intro w _
    by_cases hw : w ∈ target '' K
    · exact Or.inl (image_mono hk hw)
    · exact Or.inr hw
  obtain ⟨w,hw,⟨x,hx,rfl⟩,hne⟩ := h (target '' S) (target '' K)ᶜ (target_open _ ho)
    (hc.image target_cont).isClosed.isOpen_compl hh ⟨_,hD,mem_image_of_mem _ hz⟩
      ⟨0,h0,by rintro ⟨t,_,ht⟩; exact Complex.exp_ne_zero _ ht⟩
  exact hne (mem_image_of_mem _ (he ⟨hw,hx⟩))

/-- Each component of the strict logarithmic exterior is simply
connected. No local connectivity of the boundary is needed. -/
theorem log_exterior (hd : IsClosed D) (h : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (hu : target u ∉ D) :
    IsSimplyConnected (connectedComponentIn (target ⁻¹' Dᶜ) u) := by
  let W := target ⁻¹' Dᶜ
  let C := connectedComponentIn W u
  have hw : IsOpen W := hd.isOpen_compl.preimage target_cont
  have hc : IsOpen C := hw.connectedComponentIn
  have hh : C ⊆ W := connectedComponentIn_subset _ _
  refine isSimplyConnected_of_filledHull_subset hc
    ⟨⟨u,mem_connectedComponentIn hu⟩,isPreconnected_connectedComponentIn⟩ ?_
  intro z hz
  by_contra hn
  obtain ⟨U,ho,hz',hK⟩ := compact_piece hc.isClosed_compl (show z ∈ Cᶜ from hn) (mem_filledHull_iff.mp hz)
  have hU : U ⊆ W := compact_gap h h0 ho hK inter_subset_right
    (fun x hx => ⟨fun hC => hh hC hx.1,hx.2⟩)
  have he : IsOpen (Cᶜ ∩ U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    refine inter_mem (mem_of_superset
      (hw.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hU hx.2))) ?_)
      (ho.mem_nhds hx.2)
    intro y hy hy'
    apply hx.1
    change x ∈ connectedComponentIn W u
    rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn (hU hx.2)
  exact hK.ne_univ ((show IsClopen (Cᶜ ∩ U) from ⟨hK.isClosed,he⟩).eq_univ ⟨z,hn,hz'⟩)

end LeanLibrary.EscapePaths
