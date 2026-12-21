module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogExterior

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

def outer (D : Set ℂ) (u : ℂ) := connectedComponentIn (target ⁻¹' (closure D)ᶜ) u

theorem outer_open (D : Set ℂ) (u : ℂ) : IsOpen (outer D u) :=
  (isClosed_closure.isOpen_compl.preimage target_cont).connectedComponentIn

theorem outer_avoids (hz : w ∈ outer D u) : target w ∉ closure D :=
  connectedComponentIn_subset _ _ hz

structure Developed (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (u : ℂ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (outer D u)
  fiber : ∀ z ∈ outer D u, g z ∈ Fiber F D (target z) k

theorem Sheet.develop (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    (hu : target u ∉ closure D) (hv : v ∈ Fiber F D (target u) k) :
    ∃ g, Developed F D k u g ∧ g u = v := by
  classical
  let S := outer D u
  have ha : u ∈ S := mem_connectedComponentIn hu
  let _ : SimplyConnectedSpace S :=
    (log_exterior isClosed_closure hd.closure (subset_closure s.inside) hu).simplyConnectedSpace
  let _ : LocallyPathConnectedSpace S := (outer_open D u).locallyPathConnectedSpace
  let p : C(S,ℂ) := ⟨fun z => target z,target_cont.comp continuous_subtype_val⟩
  have hm (z : S) : p z ∉ D := fun h => outer_avoids z.property (subset_closure h)
  have he : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hm ⟨u,ha⟩⟩
  obtain ⟨G,⟨h0,hG⟩,_⟩ := s.monodromy d p hm ⟨u,ha⟩ ⟨v,hv.1,he.simple s⟩ hv.2
  let g (t : ℂ) := if ht : t ∈ S then (G ⟨t,ht⟩).val else 0
  have hg (t : ℂ) (ht : t ∈ S) : g t = (G ⟨t,ht⟩).val := dite_eq_left ht
  refine ⟨g,⟨?_,?_⟩,(hg u ha).trans (congrArg Subtype.val h0)⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show S.domRestrict g = Subtype.val ∘ G from funext fun t => hg t t.property]
    exact continuous_subtype_val.comp G.continuous
  · intro z hz
    rw [hg _ hz]
    exact ⟨(G ⟨z,hz⟩).property.1,congrFun hG ⟨z,hz⟩⟩

theorem Sheet.agree {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f g b : A → ℂ} (s : Sheet F D) (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ t, b t ∉ D) (h : ∀ t, f t ∈ Fiber F D (b t) k)
    (h' : ∀ t, g t ∈ Fiber F D (b t) k) {a : A} (ha : f a = g a) : f = g := by
  have hh (t : A) : f t ∈ chart F D k := by
    have H : Exit F D k (f t) := ⟨(h t).1,by rw [(h t).2]; exact hb _⟩
    exact ⟨H.before,H.simple s⟩
  have hh' (t : A) : g t ∈ chart F D k := by
    have H : Exit F D k (g t) := ⟨(h' t).1,by rw [(h' t).2]; exact hb _⟩
    exact ⟨H.before,H.simple s⟩
  have he := (T2Space.isSeparatedMap (project F D k)).eq_of_comp_eq
    (s.local_chart k).isLocallyInjective (hf.subtype_mk hh) (hg.subtype_mk hh')
    (funext fun t => (h t).2.trans (h' t).2.symm) a (Subtype.ext ha)
  exact funext fun t => congrArg Subtype.val (congrFun he t)

end LeanLibrary.EscapePaths
