module

public import LeanLibrary.ComplexDynamics.EscapePaths.TipChart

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

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

theorem StripLimit.compose {f : ℂ → ℂ} (h : StripLimit g a) (hc : ContinuousAt f a) :
    StripLimit (f ∘ g) (f a) := by
  intro H ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨A,hA⟩ := h H δ hδ
  exact ⟨A,fun _ hz => hh (hA _ hz)⟩

theorem StripLimit.agree {f : ℂ → ℂ} (h : StripLimit g a)
    (he : ∀ H : ℝ, ∃ A : ℝ, ∀ z ∈ strip A H, f z = g z) : StripLimit f a := by
  intro H ε hε
  obtain ⟨A,hA⟩ := h H ε hε
  obtain ⟨B,hB⟩ := he H
  refine ⟨max A B,fun z hz => ?_⟩
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hz.1
  rw [hB _ ⟨hb,hz.2⟩]
  exact hA _ ⟨ha,hz.2⟩

theorem DownLift.tip (h : DownLift Y E) (i : Inverse lower lowerDomain Y) :
    ∃ (d a : ℂ) (J : ℂ → ℂ), trace a = tip ∧ deriv trace a ≠ 0 ∧
      AnalyticAt ℂ J tip ∧ J tip = a ∧ (∀ᶠ z in 𝓝 tip, trace (J z) = z) ∧
      StripLimit (fun z => trace (E z + d)) tip ∧
      (∀ H : ℝ, ∃ A : ℝ, ∀ z ∈ strip A H, J (trace (E z+d)) = E z + d) ∧
      StripLimit E (a-d) := by
  obtain ⟨d,hd,hq⟩ := h.second i
  let G (z : ℂ) := E z+d
  have ha : AnalyticOnNhd ℂ G down := fun z hz => (h.hol z hz).add analyticAt_const
  have hx : StripLimit (trace ∘ G) tip :=
    fun H _ he => signed_limit (continuous_trace.comp_continuousOn ha.continuousOn)
      (fun z hz => hd z hz) hq H he
  obtain ⟨a,J,hta,hda,hj,h0,hr,he⟩ := hx.tip_chart ha
  have hg : StripLimit G a := by
    rw [← h0]
    exact (hx.compose hj.continuousAt).agree (by
      intro H; obtain ⟨A,hA⟩ := he H; exact ⟨A,fun z hz => (hA z hz).symm⟩)
  refine ⟨d,a,J,hta,hda,hj,h0,hr,hx,he,?_⟩
  simpa only [Function.comp_def,G,add_sub_cancel_right] using
    hg.compose (f := fun z : ℂ => z-d) (continuousAt_id.sub continuousAt_const)

theorem DownLift.project (h : DownLift Y E) (ht : StripLimit E a) :
    Lands Y (conj (turn a)) := by
  have hl := ht.compose ((turn_deriv a).continuousAt)
  intro H ε hε
  obtain ⟨A,hA⟩ := hl (H+1) ε hε
  refine ⟨A+1, fun z hz hu hv => ?_⟩
  have hh : conj z ∈ strip A (H+1) := by
    simp only [strip,mem_ofPred_eq,conj_re,conj_im]
    exact ⟨by linarith,by linarith,by linarith⟩
  have he := hA _ hh
  rw [comp_apply,h.sheet _ (strip_down _ _ hh)] at he
  rw [← dist_conj_conj,conj_conj]
  simpa [mirror] using he

theorem Lands.shift_limit (hl : Lands Y a) (t : ℝ) :
    Tendsto (fun n : ℕ => Y ((n:ℂ)+t+I)) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := hl 1 ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A-t))] with n hn
  change A-t ≤ (n:ℝ) at hn
  exact hA _ (by simpa using sub_le_iff_le_add.mp hn) (by simp) (by simp)

theorem Lands.outside (hl : Lands Y a) (h : Inverse F D Y) (s : Sheet F D) : a ∉ D := by
  intro ha
  have H (t : ℝ) : F a = target (t+I) := by
    have ht := (s.hol _ ha).continuousAt.tendsto.comp (hl.shift_limit t)
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      rw [comp_apply,h.right _ (by simp [high]),target,target,
        show -((n:ℂ)+t+I) = -((t:ℂ)+I) + (-(n:ℂ)) by ring,
        turn,turn,mul_add,Complex.exp_add]
      have hh : turn (-(n:ℂ)) = 1 := turn_one_iff.mpr ⟨-(n:ℤ),by push_cast; rfl⟩
      unfold turn at hh
      rw [hh,mul_one]
  have he := (H 0).symm.trans (H (1/2))
  rw [target,target,show -(((1/2:ℝ):ℂ)+I) = -(((0:ℝ):ℂ)+I) + (-(1/2:ℂ)) by push_cast; ring,
    turn,turn,mul_add,Complex.exp_add] at he
  have hh : turn (-(1/2:ℂ)) = 1 :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [mul_one]; exact he.symm)
  obtain ⟨n,hn⟩ := turn_one_iff.mp hh
  have Hn : (2:ℤ)*n = -1 := by
    have ht : (2:ℂ)*n = -1 := by rw [← hn]; ring
    exact_mod_cast ht
  omega

theorem first_lands (h : Inverse lower lowerDomain Y) : ∃ c ∉ lowerDomain, Lands Y c := by
  obtain ⟨E,hE⟩ := h.downLift
  obtain ⟨d,a,_,_,_,_,_,_,_,_,ht⟩ := hE.tip h
  have hl := hE.project ht
  exact ⟨_,hl.outside h lower_sheet,hl⟩

end LeanLibrary.EscapePaths
