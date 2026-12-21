module

public import LeanLibrary.ComplexDynamics.FullCopyMarks.Root

/-! FullCopyMarks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullCopyMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

/-- Continue an identity of germs through any connected subset of
the common regular set. In particular no arcwise connectivity is needed. -/
theorem continue_germ {A : Set ℂ} {f g : ℂ → ℂ} {x y : ℂ}
    (hc : IsPreconnected A) (hf : AnalyticOnNhd ℂ f A) (hg : AnalyticOnNhd ℂ g A)
    (hx : x ∈ A) (he : f =ᶠ[𝓝 x] g) (hy : y ∈ A) : f =ᶠ[𝓝 y] g := by
  let V := {z | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun z hz =>
    (hz.1.eventually_analyticAt).and hz.2.eventually_analyticAt
  have ha := hc.subset_connectedComponentIn hx (show A ⊆ V from fun z hz => ⟨hf z hz,hg z hz⟩)
  have h₁ : AnalyticOnNhd ℂ f (connectedComponentIn V x) :=
    fun z hz => (show z ∈ V from connectedComponentIn_subset _ _ hz).1
  have h₂ : AnalyticOnNhd ℂ g (connectedComponentIn V x) :=
    fun z hz => (show z ∈ V from connectedComponentIn_subset _ _ hz).2
  have hb := h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    isPreconnected_connectedComponentIn (ha hx) he
  exact Filter.eventually_of_mem (ho.connectedComponentIn.mem_nhds (ha hy))
    (fun _ hz => hb hz)

/-- Part I, §3.4. Applies to the parameter chart and the parent
multiplier as functions of the small logarithm on the whole copy. -/
theorem identify {ρ : ℝ} {Γ g : ℂ → ℂ} (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hs : radius S i j ≤ 1) (ht : radius S i j < ρ)
    (ha : AnalyticOnNhd ℂ Γ (ball 0 ρ)) (hg : AnalyticOnNhd ℂ g (levelLocus S j))
    (he : Γ ∘ (log ∘ levelMultiplier S i) =ᶠ[𝓝 (r j)] g) (hz : z ∈ levelLocus S j) :
    Γ ∘ (log ∘ levelMultiplier S i) =ᶠ[𝓝 z] g := by
  have hb : MapsTo (log ∘ levelMultiplier S i) (levelLocus S j) (ball 0 ρ) :=
    fun _ hx => mem_ball_zero_iff.mpr ((point_le h hij hx).trans_lt ht)
  exact continue_germ (copy_connected S j).isPreconnected
    (ha.comp (small_analytic h hij hs) hb) hg (copy_mem S j) he hz

/-- Part II, Appendix A. A chart enclosing the full copy propagates
the prescribed lift from its last root even before the mark is known small. -/
theorem enter_chart {ρ : ℝ} {F : ℂ → ℂ} (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hF : AnalyticOnNhd ℂ F (levelLocus S j))
    (he : exp ∘ F =ᶠ[𝓝 (r j)] levelMultiplier S i)
    (hu : ∀ c ∈ levelLocus S j, ‖F c‖ ≤ ρ) :
    radius S i j ≤ ρ ∧ ∀ c ∈ levelLocus S j,
      exp ∘ F =ᶠ[𝓝 c] levelMultiplier S i := by
  have hA : AnalyticOnNhd ℂ (exp ∘ F) (levelLocus S j) := fun c hc => (hF c hc).cexp
  have hx (c : ℂ) (hc : c ∈ levelLocus S j) :=
    continue_germ (copy_connected S j).isPreconnected hA
      (analytic_multiplier h hij) (copy_mem S j) he hc
  exact ⟨(radius_iff h hij).mpr fun c hc => ⟨F c,(hx c hc).eq_of_nhds,hu c hc⟩,hx⟩

end LeanLibrary.FullCopyMarks
