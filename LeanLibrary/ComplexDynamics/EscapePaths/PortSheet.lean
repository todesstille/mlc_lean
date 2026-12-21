module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortCover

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

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem BoundaryLoop.restrict (h : BoundaryLoop D b) (hs : V ⊆ D) :
    BoundaryLoop V b := ⟨h.cont,h.shift,fun t ht => h.outside t (hs ht)⟩

theorem BoundaryLoop.bounded (h : BoundaryLoop V b) (ho : IsOpen V) (h0 : (0:ℂ) ∈ V) :
    Bornology.IsBounded (component V) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (target_cont.comp h.cont).norm.continuousOn
  have hc : IsPathConnected (component V) := ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
    ⟨⟨_,mem_connectedComponentIn h0⟩,isPreconnected_connectedComponentIn⟩
  apply (isBounded_closedBall (x := (0:ℂ)) (r := ‖target (b t)‖)).subset
  intro x hx
  obtain ⟨p,hp⟩ := hc.joinedIn _ hx _ (mem_connectedComponentIn h0)
  have he := isCompact_range p.continuous
  have hl : Loop (range p) b := ⟨h.cont,h.shift,by
    rw [he.isClosed.closure_eq]
    rintro u ⟨s,hs⟩
    exact h.outside u (hs ▸ connectedComponentIn_subset V 0 (hp s))⟩
  let _ : ContractibleSpace J := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  have hf : IsPathConnected (range p) := isPathConnected_range p.continuous
  obtain ⟨u,hu⟩ := hl.encloses hf ⟨1,p.target⟩ (w := x) ⟨0,p.source⟩
  exact mem_closedBall_zero_iff.mpr (hu.trans (ht (mem_univ u)))

theorem PassageCharts.sheet (h : PassageCharts F D Y U L A₀) (hs : s = 1 ∨ s = -1)
    (ha : PanelMap X (filledDomain F D Y U L s c) g)
    (he : ∀ v p, recorded F D Y U L s c v p → X v = p)
    (hb : BoundaryLoop (filledDomain F D Y U L s c) b) :
    Sheet X (component (filledDomain F D Y U L s c)) := by
  let V := filledDomain F D Y U L s c
  have hV : component V ⊆ V := connectedComponentIn_subset _ _
  have hop : IsOpen (component V) := ha.op.connectedComponentIn
  have hh := ha.analytic.mono hV
  refine ⟨hop,hb.bounded ha.op ha.at_zero,mem_connectedComponentIn ha.at_zero,ha.zero,hh,?_⟩
  intro v hv
  obtain ⟨r,hr,hr',A,hA⟩ := port_disk hv
  have h₁ : ball v r ⊆ regular_values :=
    (ball_subset_ball (by linarith : r ≤ 2*r)).trans hr'
  refine cover_disk hop hh (mem_ball_self hr) h₁ ?_
  intro p hp hx
  have hn : p ≠ 0 := by rintro rfl; exact (h₁ hx).1 ha.zero
  have hv := recorded.spec ((mem_insert_iff.mp (hV hp)).resolve_left hn)
  have hrp : recorded F D Y U L s c p (X p) := by rw [he _ _ hv]; exact hv
  obtain ⟨B,hB,hi,hb⟩ := h.lift_disk hs hA hr' hx hrp
  refine ⟨B,hB,hi,in_component ?_ hB.continuousOn isPreconnected_ball hx
    (by rwa [hi]),fun x h => he _ _ (hb x h)⟩
  exact fun _ h => Or.inr ⟨_,hb _ h⟩

end LeanLibrary.EscapePaths
