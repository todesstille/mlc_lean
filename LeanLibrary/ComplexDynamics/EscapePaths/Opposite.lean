module

public import LeanLibrary.ComplexDynamics.EscapePaths.Alignment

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

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

theorem unique_incoming (hu : u ∈ basin) (he : turn (coord u) ≠ 1) :
    ∃ U ∈ 𝓝 u, InjOn (turn ∘ coord) U := by
  obtain ⟨U,hU,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (incoming_analytic u hu)).mpr (incoming_free hu he)
  obtain ⟨V,hV,hj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (turn_jet.1 _ (mem_univ _))).mpr (turn_regular (coord u))
  exact ⟨_,inter_mem hU ((incoming_analytic u hu).continuousAt.preimage_mem_nhds hV),
    fun _ hx _ hy h => hi hx.1 hy.1 (hj hx.2 hy.2 h)⟩

theorem opposite {A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A down)
    (hb : AnalyticOnNhd ℂ B down)
    (hh : ∀ z ∈ down, A z ∈ basin ∧ B z ∈ basin ∧
      turn (coord (A z)) = turn z ∧ turn (coord (B z)) = turn z)
    (hu : u ∈ down) (hn : A u ≠ B u) (he : Q (A u) = Q (B u)) :
    ∀ z ∈ down, A z = -B z := by
  have hp (z : ℂ) (hz : z ∈ down) :
      turn (coord (Q (A z))) = turn z ∧ turn (coord (Q (B z))) = turn z := by
    obtain ⟨hx,hy,hx',hy'⟩ := hh _ hz
    rw [abel hx,abel hy,turn_shift,turn_shift]
    exact ⟨hx',hy'⟩
  obtain ⟨U,hU,hi⟩ := unique_incoming ((basin_invariant _).mpr (hh u hu).1)
    (by rw [(hp u hu).1]; exact off_one hu)
  have hc := (differentiable_quadraticMap (1/4)).continuous
  have hU' := hU
  rw [he] at hU'
  have hl : A =ᶠ[𝓝 u] -B := by
    filter_upwards [down_open.mem_nhds hu,
      (hc.continuousAt.comp (ha _ hu).continuousAt).preimage_mem_nhds hU,
      (hc.continuousAt.comp (hb _ hu).continuousAt).preimage_mem_nhds hU',
      ((ha _ hu).sub (hb _ hu)).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hn))]
      with z hz hx hy hz'
    have h : Q (A z) = Q (B z) := hi hx hy ((hp _ hz).1.trans (hp _ hz).2.symm)
    rw [quadraticMap,quadraticMap,add_left_inj] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (sub_ne_zero.mp hz')
  exact fun _ hz => ha.eqOn_of_preconnected_of_eventuallyEq hb.neg down_convex.isPreconnected hu hl hz

/-- A comparison with the translate of the *same* sheet produces a
signed quadratic recurrence. There is no auxiliary opposite horn. -/
theorem DownLift.second_deck (h : DownLift Y E) (i : Inverse lower lowerDomain Y) :
    ∃ d : ℂ, turn d = 1 ∧ (∀ z ∈ down, E z + d ∈ region) ∧
      ∀ z ∈ down, trace (E (z+1) + d) = -Q (trace (E z + d)) := by
  obtain ⟨d,u,hd,hu,hh,hn,he⟩ := h.breakpoint_deck i
  let A (z : ℂ) := trace (E (z+1) + d)
  let B (z : ℂ) := trace (E z + d + 1)
  have ha : AnalyticOnNhd ℂ A down := by
    intro z hz
    have H := (h.hol _ (down_one hz)).comp (f := fun z : ℂ => z+1)
      (analyticAt_id.add analyticAt_const)
    exact (LavaursFibers.first_entire _ (mem_univ _)).comp
      (f := fun z : ℂ => E (z+1)+d) (H.add analyticAt_const)
  have hb : AnalyticOnNhd ℂ B down := fun z hz =>
    (LavaursFibers.first_entire _ (mem_univ _)).comp (f := fun z : ℂ => E z+d+1)
      (((h.hol _ hz).add analyticAt_const).add analyticAt_const)
  have H := opposite ha hb (by
    intro z hz
    refine ⟨(hh _ (down_one hz)).1,(region_step _).mpr (hh _ hz).1,?_,?_⟩
    · exact (hh _ (down_one hz)).2.trans (turn_shift z)
    · unfold B
      rw [trace_step,TransitGreen.at_cusp,abel (show trace (E z+d) ∈ basin from (hh _ hz).1),
        turn_shift,(hh _ hz).2]) hu hn he
  refine ⟨d,hd,fun _ hz => (hh _ hz).1,?_⟩
  intro z hz
  simpa [A,B,trace_step,TransitGreen.at_cusp] using H z hz

theorem DownLift.second (h : DownLift Y E) (i : Inverse lower lowerDomain Y) :
    ∃ d : ℂ, (∀ z ∈ down, E z + d ∈ region) ∧
      ∀ z ∈ down, trace (E (z+1) + d) = -Q (trace (E z + d)) := by
  obtain ⟨d,_,h⟩ := h.second_deck i
  exact ⟨d,h⟩

end LeanLibrary.EscapePaths
