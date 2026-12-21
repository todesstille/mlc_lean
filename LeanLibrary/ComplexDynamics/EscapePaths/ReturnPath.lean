module

public import LeanLibrary.ComplexDynamics.EscapePaths.Propagation

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

/-- The parameter limit survives a fixed return path, uniformly in
path time. Even the targets can vary uniformly. No choice of a second
sheet near the limiting exit is required for this part of (10). -/
theorem Exit.return_path (h : Exit F D k v) (s : Sheet F D) (d : DisksAt F D 1)
    {f : ℕ → J → ℂ} {b : J → ℂ} (hb : Continuous b) (hn : ∀ t, b t ≠ 0)
    (hf : ∀ n, Continuous (f n)) (ha : ∀ n t, Active F D (k+1) (f n t))
    (ht : TendstoUniformly (fun n => mark F (k+1) ∘ f n) b atTop)
    (h0 : Tendsto (fun n => f n 0) atTop (𝓝 v)) :
    TendstoUniformly f (fun _ => v) atTop := by
  let _ : LocallyPathConnectedSpace J := interval_locally
  apply propagate h0
  intro t
  obtain ⟨δ,hδ,hr⟩ := h.retain s d (hn t)
  let W := b ⁻¹' ball (b t) (δ/2)
  have hw : t ∈ W := mem_ball_self (half_pos hδ)
  let U := pathComponentIn W t
  have hu : U ∈ 𝓝 t :=
    ((isOpen_ball.preimage hb).pathComponentIn t).mem_nhds (mem_pathComponentIn_self hw)
  refine ⟨U,hu,?_⟩
  intro x hx hx' ε he
  obtain ⟨η,hη,H⟩ := hr ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp ht (δ/2) (half_pos hδ),
    Metric.tendsto_nhds.mp hx' η hη] with n hh hη'
  have hm : MapsTo (mark F (k+1)) (f n '' U) (ball (b t) δ) := by
    rintro _ ⟨z,hz,rfl⟩
    have H1 : dist (b z) (b t) < δ/2 := pathComponentIn_subset hz
    have H2 : dist (mark F (k+1) (f n z)) (b z) < δ/2 := (dist_comm _ _).trans_lt (hh z)
    exact (dist_triangle _ (b z) _).trans_lt (by linarith)
  have hp := H _ ((isPathConnected_pathComponentIn hw).image (hf n))
    (by rintro _ ⟨z,_,rfl⟩; exact ha n z) hm _ (mem_image_of_mem _ hx) hη'
  intro z hz
  rw [dist_comm]; exact hp (mem_image_of_mem _ hz)

theorem Sheet.lift_path (s : Sheet F D) (d : DisksAt F D 1)
    {b : J → ℂ} (hb : Continuous b) (hn : ∀ t, b t ∉ D)
    (hv : v ∈ Fiber F D (b 0) k) :
    ∃ f : J → ℂ, Continuous f ∧ f 0 = v ∧ ∀ t, f t ∈ Fiber F D (b t) k := by
  have he : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hn _⟩
  obtain ⟨G,hG,hg⟩ := s.path d ⟨b,hb⟩ hn
    (k := k) ⟨v,hv.1,he.simple s⟩ hv.2
  exact ⟨fun t => (G t).val,continuous_subtype_val.comp G.continuous,
    congrArg Subtype.val hG,fun t => ⟨(G t).property.1,congrFun hg t⟩⟩

end LeanLibrary.EscapePaths
