module

public import LeanLibrary.ComplexDynamics.EscapePaths.Two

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

theorem Two.of_pre {f : ℂ → ℂ} (h : Two (g ∘ f) a) (hf : map f (𝓝 a) = 𝓝 (f a)) :
    Two g (f a) := by
  obtain ⟨U,hU,hh⟩ := h
  refine ⟨f '' U,by rw [← hf]; exact mem_map.mpr (mem_of_superset hU (subset_preimage_image _ _)),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨w,hw,rfl⟩ he he'
  rcases hh _ hx _ hy _ hw he he' with h|h|h
  · exact Or.inl (congrArg _ h)
  · exact Or.inr (Or.inl (congrArg _ h))
  · exact Or.inr (Or.inr (congrArg _ h))

theorem turn_regular (a : ℂ) : deriv turn a ≠ 0 := by
  rw [(turn_deriv a).deriv]
  exact mul_ne_zero kappa_size.2.2 (Complex.exp_ne_zero _)

theorem trace_two (ha : a ∈ region) : Two trace a := by
  obtain ⟨n,hn⟩ := (outgoing_tail ha).exists
  let f (z : ℂ) := trace (z-n)
  have he : trace = (quadraticMap (1/4))^[n] ∘ f := funext fun z => by
    rw [comp_apply,show f z = trace (z-n) from rfl,TransitEnds.iterate,sub_add_cancel]
  have hh : AnalyticAt ℂ f a :=
    (LavaursFibers.first_entire (a-n) (mem_univ _)).comp (f := fun z : ℂ => z-n)
      (analyticAt_id.sub analyticAt_const)
  have hd : deriv f a ≠ 0 := by
    have H := ((LavaursFibers.first_entire (a-n) (mem_univ _)).differentiableAt.hasDerivAt.comp a
      ((hasDerivAt_id' a).sub_const (n:ℂ))).deriv
    change deriv f a = _ at H
    rw [H,mul_one]
    exact hn
  rw [he]
  exact (two_iterate _ _).pre hh.continuousAt
    ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hh).mpr hd)

theorem turn_later (ha : a ∈ region) (m : ℕ) :
    renorm (turn a) = turn (coord (trace (a+m))) := by
  rw [← turn_horn, (period a m).2 ha,semiconjugacy ha]
  clear ha
  induction m with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,turn_shift,← ih]

/-- The entire critical history of the projected horn passes through
the quadratic critical point at most once. -/
theorem first_two (ha : a ∈ firstDomain) : Two renorm a := by
  rcases (connectedComponentIn_subset _ _ ha : a ∈ projected) with rfl|⟨t,ht,rfl⟩
  · obtain ⟨U,hU,hg⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero at_origin).mpr
      (by rw [multiplier.deriv]; exact one_ne_zero)
    exact ⟨U,hU,fun _ h _ h' _ _ he _ => Or.inl (hg h h' he)⟩
  have ht' := (turn_jet.1 t (mem_univ _)).hasStrictDerivAt.map_nhds_eq (turn_regular t)
  apply Two.of_pre _ ht'
  obtain ⟨m,hm⟩ := ((goes_right ht).eventually (eventually_gt_atTop 4)).exists
  have hh : 4 < (recPos (trace (t+m)) 0).re := by
    rw [← TransitEnds.iterate]
    exact hm
  let f (z : ℂ) := trace (z+m)
  have hT : Two f t := (trace_two ((period t m).1.mpr ht)).pre (f := fun z : ℂ => z+m)
    (continuousAt_id.add continuousAt_const) ⟨univ,univ_mem,fun _ _ _ _ he => add_right_cancel he⟩
  have hc : ContinuousAt f t := continuous_trace.continuousAt.comp (f := fun z : ℂ => z+m)
    (continuousAt_id.add continuousAt_const)
  have hq : AnalyticAt ℂ coord (f t) := incoming_analytic _ ((period t m).1.mpr ht)
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hq).mpr (late_derivative hh)
  have hl := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (turn_jet.1 (coord (f t)) (mem_univ _))).mpr (turn_regular _)
  apply ((hT.post hc hd).post (hq.continuousAt.comp hc) hl).congr
  exact (region_open.eventually_mem ht).mono fun _ hz => turn_later hz m

end LeanLibrary.EscapePaths
