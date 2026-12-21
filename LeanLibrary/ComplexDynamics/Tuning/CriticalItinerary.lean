module

public import LeanLibrary.ComplexDynamics.Tuning.MovingBranches
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Localization of every critical orbit of a finite iterate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.ReturnFilledSet LeanLibrary.MarkedStraightening
open LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.QuadraticContact

variable {α β : ℝ} {w : ℂ} {m n : ℕ} {A W : Set ℂ}
  {Y : ℂ → ℂ → ℂ} {J M : ℂ → ℂ ≃ₜ ℂ}

variable (h : ParameterFamily α β m w S f J M Y g A B W x k R)
  (s : MovingSeam m c S J Y A W)

theorem extension_pass {U : Set ℂ} (e : Extension f g A B U x) (hf : Differentiable ℂ f) :
    SinglePass g (second g) ∧ (∀ z ∈ Bᶜ, ∀ n : ℕ, second g (g^[n] z) = 0) := by
  have he : MapsTo g Bᶜ Bᶜ :=
    e.exit.mono_left (compl_subset_compl.mpr (e.encloses.trans e.contained))
  have ho : ∀ z ∈ Bᶜ, ∀ n : ℕ, second g (g^[n] z) = 0 :=
    fun z hz n => second_zero (e.analytic _ (he.iterate n hz))
  refine ⟨fun z hz => ho _ (e.exit ?_),ho⟩
  intro ha
  exact hz (second_zero ((hf z).congr_of_eventuallyEq
    (e.agrees.symm.eventuallyEq_of_mem (e.domain.mem_nhds (e.encloses ha)))))

include h s in
theorem regular_branch (ht : t ∈ S) (hz : first (Y t) z ≠ 0) : InvertibleNear Y t z := by
  by_cases ha : z ∈ J t '' A
  · have he := seam_inside h s ht ha
    have hh : Y t =ᶠ[𝓝 z] (quadraticMap t)^[m+1] :=
      (continuousAt_const.prodMk continuousAt_id).eventually he
    apply InvertibleNear.congr _ he
    apply power_inverse
    have hd := (differentiable_quadraticMap t).iterate (m+1) z
    have hf := (hh.fderiv_eq (𝕜:=ℝ))
    rw [fderiv_eq_wirtingerPartsCLM,fderiv_eq_wirtingerPartsCLM,
      hd.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv] at hf
    exact (wirtingerPartsCLM_inj.mp hf).1 ▸ hz
  exact seam_outside h s ht ha

include h in
theorem critical_trapped (ht : t ∈ S) (hr : t ∈ returnLocus α β m w)
    (hz : first (Y t) z = 0) : ∀ i : ℕ, (Y t)^[i] z ∈ J t '' A := by
  obtain ⟨U,e⟩ := (h.patches t ht).extension
  have ha : z ∈ J t '' A := by
    by_contra hn
    have h' := parts_lt (e.positive z hn)
    rw [hz,norm_zero] at h'
    exact (norm_nonneg _).not_gt h'
  have he := e.agrees.eventuallyEq_of_mem (e.domain.mem_nhds (e.encloses ha))
  have hf := (differentiable_quadraticMap t).iterate (m+1)
  have hd : deriv ((quadraticMap t)^[m+1]) z = 0 := by
    have hh := he.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_eq_wirtingerPartsCLM,fderiv_eq_wirtingerPartsCLM,
      (hf z).wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv] at hh
    exact (wirtingerPartsCLM_inj.mp hh).1.trans hz
  have hu := (critical_transfer (φ:=M t) (hf.analyticAt z)
    ((differentiable_quadraticMap (f t)).analyticAt _)
    (he.mono fun a h' => (congrArg (M t) h').trans ((h.patches t ht).chart.1.globalEq a))).mpr hd
  rw [deriv_quadraticMap,mul_eq_zero,or_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hu
  have hcrit : Y t z = t := by
    apply (M t).injective
    rw [(h.patches t ht).chart.1.globalEq z,hu,h.mark t ht]
    simp [quadraticMap]
  have hs := ((h.patches t ht).parameter_test (h.mark t ht)).mp ((h.test t ht).mpr hr)
  have hh (i : ℕ) : (Y t)^[i] t = ((quadraticMap t)^[m+1])^[i] t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      exact ((h.patches t ht).inside ((h.patches t ht).window (hs i))).symm
  rintro (_|i)
  · exact ha
  · rw [iterate_succ_apply,hcrit,hh]
    exact (h.patches t ht).window (hs _)

include h in
theorem critical_power_trapped (ht : t ∈ S) (hr : t ∈ returnLocus α β m w)
    (hp : Piecewise (Y t) (first (Y t)) (second (Y t)) k)
    (hz : first ((Y t)^[n]) z = 0) : ∀ i : ℕ, (Y t)^[i] z ∈ J t '' A := by
  obtain ⟨U,e⟩ := (h.patches t ht).extension
  have hs := (extension_pass e ((differentiable_quadraticMap _).iterate _)).1
  induction n generalizing z with
  | zero =>
    change first id z = 0 at hz
    simp [first] at hz
  | succ n ih =>
    rw [(stage_parts e.smooth hs hp.bound (n+1) z).2 n rfl,mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact critical_trapped h ht hr hz
    have hh := ih hz
    rintro (_|i)
    · exact by_contra fun hn => e.exit hn (e.contained (e.encloses (hh 0)))
    exact hh i

include h s in
theorem regular_power (ht : t ∈ S) (hp : Piecewise (Y t) (first (Y t)) (second (Y t)) k)
    (hz : first ((Y t)^[n]) z ≠ 0) : InvertibleNear (fun u => (Y u)^[n]) t z := by
  obtain ⟨U,e⟩ := (h.patches t ht).extension
  have hs := (extension_pass e ((differentiable_quadraticMap _).iterate _)).1
  induction n generalizing z with
  | zero => exact ⟨fun _ => id,continuousAt_snd,.of_forall fun _ => rfl,
      .of_forall fun _ => ⟨continuousAt_snd,rfl⟩⟩
  | succ n ih =>
    rw [(stage_parts e.smooth hs hp.bound (n+1) z).2 n rfl] at hz
    exact (regular_branch h s ht (left_ne_zero_of_mul hz)).comp
      (ih (z:=Y t z) (right_ne_zero_of_mul hz))

include h s in
theorem inner_power (ht : t ∈ S) (hz : ∀ i : ℕ, (Y t)^[i] z ∈ J t '' A) (n : ℕ) :
    uncurry (fun u => (Y u)^[n]) =ᶠ[𝓝 (t,z)]
      uncurry (fun u => (quadraticMap u)^[(m+1)*n]) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he := seam_inside h s ht (show z ∈ J t '' A from hz 0)
    have hc := (power_analytic (m+1) (t,z)).continuousAt.congr he.symm
    have ht' : ContinuousAt (fun p : ℂ × ℂ => (p.1,Y p.1 p.2)) (t,z) :=
      continuousAt_fst.prodMk hc
    filter_upwards [he,ht'.eventually (ih (z:=Y t z) (fun i => hz (i+1)))] with p hp hp'
    change (Y p.1)^[n+1] p.2 = (quadraticMap p.1)^[(m+1)*(n+1)] p.2
    change Y p.1 p.2 = (quadraticMap p.1)^[m+1] p.2 at hp
    rw [iterate_succ_apply,Nat.mul_succ,iterate_add_apply,← hp]
    exact hp'

include h in
theorem outer_power (ht : t ∈ S) (n : ℕ) :
    EqOn ((Y t)^[n]) (g^[n]) Bᶜ ∧ MapsTo ((Y t)^[n]) Bᶜ Bᶜ := by
  obtain ⟨U,e⟩ := (h.patches t ht).extension
  have hh : MapsTo (Y t) Bᶜ Bᶜ :=
    e.exit.mono_left (compl_subset_compl.mpr (e.encloses.trans e.contained))
  refine ⟨?_,hh.iterate n⟩
  have he : EqOn (Y t) g Bᶜ := by
    intro z hz
    have hz' : J t z = z := (h.patches t ht).fixed hz
    have ha : z ∉ A := fun hn =>
      hz (e.contained (e.encloses ⟨z,hn,hz'⟩))
    exact (congrArg (Y t) hz').symm.trans ((h.patches t ht).outside _ ha)
  intro z hz
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',he (hh.iterate n hz),ih]

include h in
theorem outer_distinct (ht : t ∈ S) (n : ℕ) :
    ∃ a ∈ Bᶜ, ∃ b ∈ Bᶜ, (Y t)^[n] a ≠ (Y t)^[n] b := by
  obtain ⟨U,e⟩ := (h.patches t ht).extension
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem e.outer.compl_mem_cocompact
  have ha' := (outer_power h ht n).2 ha
  refine ⟨a,ha,Y t a,(outer_power h ht 1).2 ha,?_⟩
  intro he
  rw [← iterate_succ_apply,iterate_succ_apply'] at he
  have he' : Tendsto (fun _ : ℕ => (Y t)^[n] a) atTop (cobounded ℂ) := by
    apply (e.escape _ ha').congr'
    exact .of_forall fun j => iterate_fixed he.symm j
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x:=‖(Y t)^[n] a‖))
    (tendsto_norm_cobounded_atTop.comp he')

end Variation

end LeanLibrary.Tuning
