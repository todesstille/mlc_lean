module

public import LeanLibrary.ComplexDynamics.EscapePaths.CriticalEnd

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

open Function.Periodic

/-- An inverse above the punctured unit disk about the critical value,
written on its universal cover. -/
structure Around (F : ℂ → ℂ) (D : Set ℂ) (g : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ g (high 0)
  inside : MapsTo g (high 0) D
  right : ∀ z ∈ high 0, F (g z) = 1 + turn z

def up (g : ℂ → ℂ) := (high 0).indicator g

theorem up_near (hu : u ∈ high 0) : up g =ᶠ[𝓝 u] g :=
  ((high_open 0).eventually_mem hu).mono fun _ hz => indicator_of_mem hz g

theorem up_val (hu : u ∈ high 0) : up g u = g u := (up_near hu).self_of_nhds

theorem Around.period_of_match (h : Around F D g) (s : Sheet F D) (hu : u ∈ high 0)
    (ht : turn (τ:ℂ) = 1) (he : g (u+τ) = g u) : Periodic (up g) (τ:ℂ) := by
  let G (z : ℂ) := g (z+τ)
  have heq (z : ℂ) : z+τ ∈ high 0 ↔ z ∈ high 0 := by simp [high]
  have hG : AnalyticOnNhd ℂ G (high 0) := fun z hz =>
    (h.hol (z+τ) ((heq _).mpr hz)).comp (f := fun z : ℂ => z+τ) (analyticAt_id.add analyticAt_const)
  have hx : F (g u) ∈ regular_values := by rw [h.right u hu]; exact one_plus_regular hu
  have hh : D.indicator F (g u) ∈ regular_values := by rw [indicator_of_mem (h.inside hu)]; exact hx
  obtain ⟨e,hs,hf⟩ := s.cover.isLocalHomeomorphOn _ hh
  have he' : G u = g u := he
  have H : G =ᶠ[𝓝 u] g := by
    filter_upwards [(high_open 0).mem_nhds hu,(h.hol u hu).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hs),(hG u hu).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (show G u ∈ e.source from he'.symm ▸ hs))] with z hz h1 h2
    apply e.injOn h2 h1
    rw [← hf,indicator_of_mem (h.inside hz),indicator_of_mem (show G z ∈ D from
      h.inside ((heq z).mpr hz))]
    unfold G
    rw [h.right _ ((heq _).mpr hz),h.right _ hz,
      show turn (z+τ) = turn z * turn τ by rw [turn,turn,turn,mul_add,Complex.exp_add],
      ht,mul_one]
  intro z
  by_cases hz : z ∈ high 0
  · rw [up_val ((heq _).mpr hz),up_val hz]
    exact hG.eqOn_of_preconnected_of_eventuallyEq h.hol (high_convex 0).isPreconnected hu H hz
  simp [up,indicator_of_notMem hz,indicator_of_notMem (mt (heq z).mp hz)]

theorem Around.periods (h : Around F D g) (s : Sheet F D)
    (hc : CriticalEnd F D) (ht : ∀ a ∈ D, Two F a) :
    Periodic (up g) 1 ∨ (Periodic (up g) 2 ∧ ∀ z ∈ high 0, g (z+1) ≠ g z) := by
  let : (atHeight).NeBot := height_neBot
  have step {z : ℂ} (hz : z ∈ high 0) (he : g (z+1) = g z) : Periodic (up g) 1 := by
    simpa using h.period_of_match (τ := 1) s hz (turn_one_iff.mpr ⟨1,by norm_num⟩) (by simpa)
  by_cases hp : Periodic (up g) 1
  · exact Or.inl hp
  have hn (z : ℂ) (hz : z ∈ high 0) : g (z+1) ≠ g z := fun he => hp (step hz he)
  obtain ⟨a,ha,hl⟩ := hc g h.hol h.inside h.right
  obtain ⟨U,hU,hg⟩ := ht a ha
  have hH (t : ℝ) : Tendsto (fun z : ℂ => z+t) atHeight atHeight := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def] using (tendsto_comap (f := Complex.im) (x := atTop))
  have hq (t : ℝ) := (hl.comp (hH t)).eventually_mem hU
  obtain ⟨z,hz,h0,h1,h2⟩ := ((above 0).and ((hl.eventually_mem hU).and
    ((hq 1).and (hq 2)))).exists
  have hz' : z+1 ∈ high 0 := by simpa [high] using hz
  have hz'' : z+1+1 ∈ high 0 := by simpa [high] using hz
  change g (z+(1:ℝ)) ∈ U at h1
  change g (z+(2:ℝ)) ∈ U at h2
  rw [Complex.ofReal_one] at h1
  rw [show z+(2:ℝ) = z+1+1 by push_cast; ring] at h2
  have H := hg _ h0 _ h1 _ h2 (by rw [h.right _ hz,h.right _ hz',turn_shift])
    (by rw [h.right _ hz,h.right _ hz'',turn_shift,turn_shift])
  have he := (H.resolve_left (hn z hz).symm).resolve_right (hn _ hz').symm
  refine Or.inr ⟨?_,hn⟩
  have hτ : turn ((2:ℝ):ℂ) = 1 := turn_one_iff.mpr ⟨2,by norm_num⟩
  simpa using h.period_of_match s hz hτ (by rw [show z+(2:ℝ) = z+1+1 by push_cast; ring]; exact he.symm)

end LeanLibrary.EscapePaths
