module

public import LeanLibrary.ComplexDynamics.EscapePaths.Solution

public import Mathlib.Analysis.Complex.Periodic

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open Function.Periodic
local notation "atHeight" => Filter.comap Complex.im atTop

def high (r : ℝ) := {z : ℂ | r < z.im}

theorem high_open (r : ℝ) : IsOpen (high r) := isOpen_lt continuous_const continuous_im

theorem high_convex (r : ℝ) : Convex ℝ (high r) := by
  intro x hx y hy a b ha hb he
  change r < x.im at hx
  change r < y.im at hy
  change r < (a • x + b • y).im
  simp only [add_im,smul_im,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · subst a; simpa [show b = 1 by linarith] using hy
  nlinarith [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,
    congrArg (· * r) he]

theorem height_neBot : (atHeight).NeBot := by
  refine comap_neBot fun U hU => ?_
  obtain ⟨t,ht⟩ := Filter.nonempty_of_mem hU
  exact ⟨(t:ℂ)*I,by simpa⟩

theorem above (r : ℝ) : ∀ᶠ z in atHeight, z ∈ high r :=
  (tendsto_comap (f := Complex.im)).eventually (eventually_gt_atTop r)

/-- We need only the absence of isolated punctures, which is weaker
than regular openness of the domain. -/
def NoPuncture (D : Set ℂ) : Prop := ∀ z, D ∈ 𝓝[≠] z → z ∈ D

theorem interior_limit (hd : NoPuncture D) (hg : AnalyticAt ℂ g 0)
    (hu : ∀ᶠ u in 𝓝[≠] (0:ℂ), g u ∈ D) : g 0 ∈ D := by
  rcases hg.eventually_constant_or_nhds_le_map_nhds with hc|ho
  · obtain ⟨w,hw,hm⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and hu).exists
    exact hw ▸ hm
  · apply hd
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨insert (g 0) D,ho ?_,?_⟩
    · apply mem_map.mpr
      filter_upwards [eventually_nhdsWithin_iff.mp hu] with u hu
      by_cases hn : u = 0
      · exact Or.inl (congrArg g hn)
      · exact Or.inr (hu hn)
    · rintro w ⟨h|h,hn⟩
      · exact (hn h).elim
      exact h

theorem periodic_limit (hd : NoPuncture D) (hb : Bornology.IsBounded D)
    (ht : 0 < τ) (hg : AnalyticOnNhd ℂ g (high r)) (hm : MapsTo g (high r) D)
    (hp : ∀ z ∈ high r, g (z+τ) = g z) :
    ∃ a ∈ D, Tendsto g atHeight (𝓝 a) := by
  classical
  let G := (high r).indicator g
  have he (z : ℂ) (hz : z ∈ high r) : G =ᶠ[𝓝 z] g :=
    ((high_open r).eventually_mem hz).mono fun _ h => indicator_of_mem h g
  have hper : Periodic G (τ : ℂ) := by
    intro z
    have hh : z + τ ∈ high r ↔ z ∈ high r := by simp [high]
    by_cases hz : z ∈ high r
    · exact (he _ (hh.mpr hz)).self_of_nhds.trans
        ((hp z hz).trans (he _ hz).self_of_nhds.symm)
    · simp [G,indicator_of_notMem hz,indicator_of_notMem (mt hh.mp hz)]
  have hh : ∀ᶠ z in atHeight, DifferentiableAt ℂ G z :=
    (above r).mono fun z hz => (hg z hz).differentiableAt.congr_of_eventuallyEq (he _ hz)
  have hc : ∀ᶠ z in atHeight, G z ∈ D := (above r).mono fun z hz =>
    (he _ hz).self_of_nhds.symm ▸ hm hz
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  have hG : BoundedAtFilter atHeight G := by
    refine Asymptotics.isBigO_iff.mpr ⟨M,hc.mono fun z hz => ?_⟩
    simpa using hM _ hz
  have ha : AnalyticAt ℂ (cuspFunction τ G) 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp
      (eventually_differentiableAt_cuspFunction_nhds_ne_zero ht hper hh)] with z hz
    by_cases hn : z = 0
    · subst z; exact differentiableAt_cuspFunction_zero ht hper hh hG
    exact hz hn
  refine ⟨_,interior_limit hd ha ?_,(tendsto_at_I_inf ht hper hh hG).congr'
    ((above r).mono fun z hz => (he z hz).self_of_nhds)⟩
  filter_upwards [(invQParam_tendsto ht).eventually hc,self_mem_nhdsWithin] with z hz hn
  rw [cuspFunction_eq_of_ne_zero _ _ hn]
  exact hz

end LeanLibrary.EscapePaths
