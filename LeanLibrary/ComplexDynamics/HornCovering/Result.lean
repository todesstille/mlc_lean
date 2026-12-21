module

public import LeanLibrary.ComplexDynamics.HornCovering.Section

/-! HornCovering — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornCovering

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

theorem partial_cover (ho : IsOpen U) (hv : IsOpen V) (hz : 0 ∉ V)
    (hf : AnalyticOnNhd ℂ f U) (hd : ∀ x ∈ U, f x ∈ V → deriv f x ≠ 0)
    (hl : ∀ (D : Set ℂ), IsOpen D → Convex ℝ D → D ⊆ V → ∀ x ∈ U, f x ∈ D →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ g (f x) = x ∧ MapsTo g D U ∧ ∀ z ∈ D, f (g z) = z) :
    IsCoveringMapOn (U.indicator f) V := by
  have he {x : ℂ} (hx : x ∈ U) : U.indicator f =ᶠ[𝓝 x] f :=
    (ho.eventually_mem hx).mono fun _ h => indicator_of_mem h _
  have hs : U.indicator f ⁻¹' V ⊆ U := by
    intro w hw
    by_contra hn
    exact hz (show (0:ℂ) ∈ V from (indicator_of_notMem hn f) ▸ (show U.indicator f w ∈ V from hw))
  refine covered_by_lifts hv (fun z hz => (hf _ (hs hz)).congr (he (hs hz)).symm) ?_ ?_
  · intro z hh
    rw [(he (hs hh)).deriv_eq]
    exact hd _ (hs hh) ((he (hs hh)).self_of_nhds ▸ (show U.indicator f z ∈ V from hh))
  · intro D hD hc hV x hx
    have hu := hs (show U.indicator f x ∈ V from hV hx)
    rw [indicator_of_mem hu] at hx ⊢
    obtain ⟨g,hg,hi,hm,hh⟩ := hl D hD hc hV x hu hx
    exact ⟨g,hg,hi,fun w hw => (indicator_of_mem (hm hw) f).trans (hh w hw)⟩

theorem horn_cover : IsCoveringMapOn (region.indicator horn) free := by
  have hz : (0:ℂ) ∉ free := fun h => h turn_jet.2.1
  refine partial_cover region_open free_open hz HornNormalization.analytic
    (fun _ hx hh => horn_free hx hh) ?_
  intro D hD hc hV x hu hx
  exact lift_horn (g := id) hD hc analyticOnNhd_id (fun _ h => hV h) hx hu rfl

theorem values_open : IsOpen regular_values :=
  (isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl.inter
    (isClosed_singleton (x := (1:ℂ))).isOpen_compl

theorem projected_cover : IsCoveringMapOn (projected.indicator renorm) regular_values := by
  have hz : (0:ℂ) ∉ regular_values := fun h => h.1 rfl
  refine partial_cover projected_open values_open hz projected_analytic
    (fun _ hx hh hd => hh.2 (only_value hx hd)) ?_
  intro D hD hc hV x hu hx
  obtain ⟨g,hg,hi,hm,he⟩ := lift_projected (g := id) hD hc analyticOnNhd_id (fun _ h => hV h)
    hx hu rfl
  exact ⟨g,hg,hi,fun _ h => Or.inr (hm h),he⟩

end LeanLibrary.HornCovering
