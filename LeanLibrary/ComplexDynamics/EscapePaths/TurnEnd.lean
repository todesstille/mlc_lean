module

public import LeanLibrary.ComplexDynamics.EscapePaths.Trap

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

theorem lift_end (hg : AnalyticOnNhd ℂ g (high r)) (hn : ∀ z ∈ high r, g z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (high r) ∧ ∀ z ∈ high r, turn (G z) = g z := by
  let : (atHeight).NeBot := height_neBot
  obtain ⟨z,hz⟩ := (above r).exists
  obtain ⟨G,hG,_,he⟩ := lift_turn (high_open r) (high_convex r) hg hn hz
    (projects (hn z hz))
  exact ⟨G,hG,he⟩

theorem turn_limit (hg : ContinuousOn g (high r))
    (ht : Tendsto (turn ∘ g) atHeight (𝓝 1)) : ∃ a, Tendsto g atHeight (𝓝 a) := by
  let : (atHeight).NeBot := height_neBot
  obtain ⟨R,hR,hm⟩ := late (ht.eventually (ball_mem_nhds 1 one_pos)) r
  obtain ⟨u,hu⟩ := (above R).exists
  have hn (z : ℂ) (hz : z ∈ ball (1:ℂ) 1) : id z ≠ 0 := by
    intro he
    rw [show z = 0 from he,mem_ball,dist_zero_left,norm_one] at hz
    exact lt_irrefl _ hz
  obtain ⟨G,hG,h0,he⟩ := lift_turn (g := id) isOpen_ball (convex_ball 1 1)
    analyticOnNhd_id hn (hm u hu) (show turn (g u) = id ((turn ∘ g) u) from rfl)
  have hc := hg.mono (high_mono hR.le)
  have hC := hG.continuousOn.comp (turn_jet.1.continuousOn.comp hc (mapsTo_univ _ _))
    (show MapsTo (turn ∘ g) (high R) (ball 1 1) from fun z hz => hm z hz)
  have hh := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (high_convex R).isPreconnected
    ((continuousOn_const (c := kappa)).mul hC) ((continuousOn_const (c := kappa)).mul hc)
    (fun z hz => Subtype.ext (he _ (hm z hz))) hu (congrArg (kappa * ·) h0)
  refine ⟨G 1,((hG 1 (mem_ball_self one_pos)).continuousAt.tendsto.comp ht).congr' ?_⟩
  exact (above R).mono fun _ hz => mul_left_cancel₀ kappa_size.2.2 (hh hz)

theorem incoming_limit (hg : ContinuousOn g (high r))
    (hm : MapsTo g (high r) basin) (ht : Tendsto (coord ∘ g) atHeight (𝓝 y))
    (hn : ∀ᶠ z in atHeight, coord (g z) ≠ y) :
    ∃ a ∈ basin, Tendsto g atHeight (𝓝 a) := by
  obtain ⟨R,hR,hb⟩ := late (ht.norm.eventually (gt_mem_nhds (lt_add_one _))) r
  have hs : closure (g '' high R) ⊆ basin := by
    refine IncomingCompactness.compact
      ((high_convex R).isPreconnected.image g (hg.mono (high_mono hR.le)))
      (image_subset_iff.mpr (hm.mono_left (high_mono hR.le))) (a := ‖y‖+1) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hb z hz).le
  have hk : IsCompact (ExteriorLogarithm.filled (1/4)) := by
    apply Polynomial.isCompact_filledJuliaSet
    simp
  have hc := hk.of_isClosed_subset isClosed_closure (fun _ hz => stays_filled (hs hz))
  obtain ⟨a,ha,_,hl⟩ := analytic_trap hg hc
    ((above R).mono fun _ hz => subset_closure (mem_image_of_mem _ hz))
    (incoming_analytic.mono hs) ht hn
  exact ⟨a,hs ha,hl⟩

theorem outgoing_limit (hg : ContinuousOn g (high r))
    (hy : y ∈ basin) (ht : Tendsto (trace ∘ g) atHeight (𝓝 y))
    (hn : ∀ᶠ z in atHeight, trace (g z) ≠ y) :
    ∃ a ∈ region, Tendsto g atHeight (𝓝 a) := by
  obtain ⟨δ,hδ,hh⟩ := confinement hy
  obtain ⟨R,hR,hb⟩ := late (Metric.tendsto_nhds.mp ht _ hδ) r
  obtain ⟨C,hC⟩ := hh _ ((high_convex R).isPreconnected.image g
    (hg.mono (high_mono hR.le))) (by rintro _ ⟨z,hz,rfl⟩; exact hb z hz)
  obtain ⟨a,_,he,hl⟩ := analytic_trap hg (isCompact_closedBall (0:ℂ) C)
    ((above R).mono fun _ hz => mem_closedBall_zero_iff.mpr (hC _ (mem_image_of_mem _ hz)))
    (LavaursFibers.first_entire.mono (subset_univ _)) ht hn
  exact ⟨a,show trace a ∈ basin by rw [he]; exact hy,hl⟩

end LeanLibrary.EscapePaths
