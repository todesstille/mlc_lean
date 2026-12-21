module

public import LeanLibrary.ComplexDynamics.EscapePaths.TurnEnd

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

/-- The nonzero critical value cannot be an asymptotic value of an
inverse sheet on a punctured disk. -/
def CriticalEnd (F : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (high 0) → MapsTo g (high 0) D →
    (∀ z ∈ high 0, F (g z) = 1 + turn z) → ∃ a ∈ D, Tendsto g atHeight (𝓝 a)

theorem one_plus_regular (hu : u ∈ high 0) : 1 + turn u ∈ regular_values := by
  constructor
  · intro h
    have hh : ‖turn u‖ < 1 := by
      rw [turn_norm,Real.exp_lt_one_iff,neg_mul]
      have h' : 0 < u.im := hu
      exact neg_neg_of_pos (by positivity)
    rw [show turn u = -1 by linear_combination h,norm_neg,norm_one] at hh
    exact lt_irrefl _ hh
  · exact fun h => Complex.exp_ne_zero _ (add_eq_left.mp h)

theorem one_plus_limit : Tendsto (fun z => 1 + turn z) atHeight (𝓝 1) := by
  have hh : Tendsto turn atHeight (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [turn_norm,neg_mul]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_comap.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
  simpa using hh.const_add 1

theorem first_critical_end : CriticalEnd renorm firstDomain := by
  let : (atHeight).NeBot := height_neBot
  intro g hg hm he
  have hn (z : ℂ) (hz : z ∈ high 0) : g z ≠ 0 := by
    intro h
    exact (one_plus_regular hz).1 ((he z hz).symm.trans (by rw [h,renorm_zero]))
  obtain ⟨G,hG,hg'⟩ := lift_end hg hn
  have hr : MapsTo G (high 0) region := by
    intro z hz
    rcases (connectedComponentIn_subset _ _ (hm hz) : g z ∈ projected) with h|⟨t,ht,ht'⟩
    · exact (hn z hz h).elim
    exact (deck ht ((hg' z hz).trans ht'.symm)).1
  let W := trace ∘ G
  let V := coord ∘ W
  have hW := continuous_trace.comp_continuousOn hG.continuousOn
  have hw : MapsTo W (high 0) basin := fun _ hz => hr hz
  have hV : ContinuousOn V (high 0) := incoming_analytic.continuousOn.comp hW hw
  have hh (z : ℂ) (hz : z ∈ high 0) : turn (V z) = 1 + turn z := by
    change turn (coord (trace (G z))) = _
    rw [← turn_horn,← semiconjugacy (hr hz),hg' z hz,he z hz]
  have hl : Tendsto (turn ∘ V) atHeight (𝓝 1) :=
    one_plus_limit.congr' ((above 0).mono fun _ hz => (hh _ hz).symm)
  obtain ⟨b,hb⟩ := turn_limit hV hl
  have htb : turn b = 1 := tendsto_nhds_unique ((turn_deriv b).continuousAt.tendsto.comp hb) hl
  have hv : ∀ᶠ z in atHeight, V z ≠ b := by
    filter_upwards [above 0] with z hz h
    exact (one_plus_regular hz).2 ((hh z hz).symm.trans ((congrArg turn h).trans htb))
  obtain ⟨y,hy,hy'⟩ := incoming_limit hW hw hb hv
  have hy'' : coord y = b :=
    tendsto_nhds_unique ((incoming_analytic y hy).continuousAt.tendsto.comp hy') hb
  obtain ⟨a,ha,ha'⟩ := outgoing_limit hG.continuousOn hy hy'
    (hv.mono fun z hz H => hz ((congrArg coord H).trans hy''))
  have ht : Tendsto g atHeight (𝓝 (turn a)) :=
    ((turn_deriv a).continuousAt.tendsto.comp ha').congr' ((above 0).mono fun _ hz => hg' _ hz)
  have hc : turn a ∈ projected := Or.inr (mem_image_of_mem _ ha)
  obtain ⟨z,hz,hz'⟩ := ((above 0).and
    (ht.eventually (projected_open.connectedComponentIn.eventually_mem
      (mem_connectedComponentIn hc)))).exists
  exact ⟨turn a,by
    unfold firstDomain
    rw [connectedComponentIn_eq (hm hz),← connectedComponentIn_eq hz']
    exact mem_connectedComponentIn hc,ht⟩

end LeanLibrary.EscapePaths
