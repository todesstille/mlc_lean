module

public import LeanLibrary.ComplexDynamics.EscapePaths.HornDegree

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

theorem late {P : ℂ → Prop} (hp : ∀ᶠ z in atHeight, P z) (r : ℝ) :
    ∃ B > r, ∀ z ∈ high B, P z := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventually_comap.mp hp)
  exact ⟨max R (r+1),by linarith [le_max_right R (r+1)],
    fun z hz => hR _ ((le_max_left _ _).trans (le_of_lt hz)) z rfl⟩

theorem high_mono (h : r ≤ R) : high R ⊆ high r := fun _ hz => lt_of_le_of_lt h hz

/-- A precompact lift of a converging target cannot wander among
different points of an analytic fiber, even at a ramified value. -/
theorem analytic_trap (hg : ContinuousOn g (high r))
    (hk : IsCompact S) (hm : ∀ᶠ z in atHeight, g z ∈ S)
    (hf : AnalyticOnNhd ℂ F S) (ht : Tendsto (F ∘ g) atHeight (𝓝 y))
    (hn : ∀ᶠ z in atHeight, F (g z) ≠ y) :
    ∃ a ∈ S, F a = y ∧ Tendsto g atHeight (𝓝 a) := by
  let : (atHeight).NeBot := height_neBot
  obtain ⟨a,ha,hc⟩ := hk.exists_mapClusterPt (u := g) (f := atHeight)
    (le_principal_iff.mpr (mem_map.mpr hm))
  have hh := hf a ha
  have he : ∀ᶠ w in 𝓝[≠] a, F w ≠ y := by
    rcases hh.eventually_eq_or_eventually_ne (analyticAt_const (v := y)) with h|h
    · obtain ⟨z,hz,hz'⟩ := ((hc.frequently h).and_eventually hn).exists
      exact (hz' hz).elim
    exact h
  have hl : Tendsto g atHeight (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
      (hh.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
    let ρ := min ε (δ/2)
    have hρ : 0 < ρ := lt_min hε (half_pos hδ)
    have hs : sphere a ρ ⊆ ball a δ := sphere_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hδ))
    obtain ⟨p,hp,hq⟩ := (isCompact_sphere a ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hρ.le) (f := fun z => dist (F z) y)
      (fun z hz => ((hd z (hs hz)).1.continuousAt.continuousWithinAt.tendsto.dist
        (tendsto_const_nhds (x := y))))
    have hpos : 0 < dist (F p) y := dist_pos.mpr ((hd _ (hs hp)).2 (by
      intro h
      have hh : p = a := h
      exact hρ.ne (by rw [← mem_sphere.mp hp,hh,dist_self])))
    obtain ⟨B,hB,hb⟩ := late (Metric.tendsto_nhds.mp ht _ hpos) r
    obtain ⟨z,hz,hz'⟩ := ((hc.frequently (isOpen_ball.eventually_mem
      (mem_ball_self hρ))).and_eventually (above B)).exists
    filter_upwards [above B] with w hw
    by_contra! h
    obtain ⟨u,hu,hu'⟩ := (high_convex B).isPreconnected.intermediate_value hz' hw
      (f := fun z => dist (g z) a) (fun u hu =>
        ((hg.mono (high_mono hB.le)) u hu).tendsto.dist (tendsto_const_nhds (x := a)))
      (show ρ ∈ Icc (dist (g z) a) (dist (g w) a) from
        ⟨(mem_ball.mp hz).le,(min_le_left _ _).trans h⟩)
    exact not_lt_of_ge (hq (show g u ∈ sphere a ρ from hu')) (hb u hu)
  exact ⟨a,ha,tendsto_nhds_unique (hh.continuousAt.tendsto.comp hl) ht,hl⟩

end LeanLibrary.EscapePaths
