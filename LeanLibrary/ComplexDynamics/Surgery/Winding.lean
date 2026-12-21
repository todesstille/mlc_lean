module

public import LeanLibrary.ComplexDynamics.Surgery.Angular

/-! Recovering the degree on an external collar from a single regular fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

/-- Remove each simple zero exactly once and take a single-valued logarithm
of the remaining factor on the simply connected domain. -/
theorem remove_zeros (ho : IsOpen D) (hs : IsSimplyConnected D)
    {S : Finset ℂ} (ha : AnalyticOnNhd ℂ f D) (hS : ↑S ⊆ D)
    (hz : ∀ z ∈ D, f z = 0 ↔ z ∈ S) (hr : ∀ z ∈ S, deriv f z ≠ 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l D ∧ ∀ z ∈ D, f z = Complex.exp (l z) * ∏ x ∈ S, (z-x) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hn : (0:ℂ) ∉ f '' D := by
      rintro ⟨z,hz',h⟩
      simpa using (hz z hz').mp h
    obtain ⟨l,hl,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho ha.continuousOn hn
    exact ⟨l,hl,fun z h => by simpa using (he h).symm⟩
  | @insert x S hx ih =>
    have hx' : x ∈ insert x S := Finset.mem_insert_self _ _
    have hf := (hz x (hS hx')).mpr hx'
    have hm (z : ℂ) : (z - x) * dslope f x z = f z := by
      simpa [hf] using sub_smul_dslope f x z
    have hz' (z) (hd : z ∈ D) : dslope f x z = 0 ↔ z ∈ S := by
      by_cases h : z = x
      · rw [h,dslope_same]
        simp [hx,hr x hx']
      have ht := hz z hd
      rw [← hm z,mul_eq_zero,Finset.mem_insert] at ht
      simpa [h,sub_ne_zero.mpr h] using ht
    have hr' (z) (hd : z ∈ S) : deriv (dslope f x) z ≠ 0 := by
      have hd' : z ∈ insert x S := Finset.mem_insert_of_mem hd
      have he : f = (fun z => z-x) * dslope f x := funext fun _ => (hm _).symm
      have hu := hr z hd'
      have ht := congrArg (fun F : ℂ → ℂ => deriv F z) he
      simp only [deriv_mul (show DifferentiableAt ℂ (fun w : ℂ => w-x) z by fun_prop)
        ((ha.dslope x) z (hS hd')).differentiableAt,(hz' z (hS hd')).mpr hd,mul_zero,zero_add] at ht
      exact fun hn => hu (ht.trans (by rw [hn,mul_zero]))
    obtain ⟨l,hl,he⟩ := ih (ha.dslope x)
      (fun z h => hS (Finset.mem_insert_of_mem h)) hz' hr'
    refine ⟨l,hl,fun z h => ?_⟩
    rw [← hm z,he z h,Finset.prod_insert hx]
    ring

theorem log_analytic {U : Set ℂ} (ho : IsOpen U) (hc : ContinuousOn q U)
    (hf : DifferentiableOn ℂ (Complex.exp ∘ q) U) : AnalyticOnNhd ℂ q U := by
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  have ha := (hf.differentiableAt (ho.mem_nhds hz)).div_const (Complex.exp (q z))
  have hb : (Complex.exp ∘ q) z / Complex.exp (q z) ∈ Complex.slitPlane := by
    rw [comp_apply,div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  apply DifferentiableAt.differentiableWithinAt
  apply ((ha.clog hb).add_const (q z)).congr_of_eventuallyEq
  have hh := Complex.continuous_im.continuousAt.comp
    ((hc.continuousAt (ho.mem_nhds hz)).sub (continuousAt_const (y:=q z)))
  have ht : Tendsto (fun w => (q w - q z).im) (𝓝 z) (𝓝 0) := by
    simpa [ContinuousAt,comp_def,Pi.sub_def] using hh
  filter_upwards [ht.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos)),
    ht.eventually (gt_mem_nhds Real.pi_pos)] with w h₁ h₂
  rw [comp_apply,← Complex.exp_sub,Complex.log_exp h₁ h₂.le,sub_add_cancel]

/-- The degree is read at a regular value, without any multiplicity convention. -/
structure Fiber (f : ℂ → ℂ) (D : Set ℂ) (y : ℂ) (d : ℕ) : Prop where
  regular : ∀ z ∈ D, f z = y → deriv f z ≠ 0
  card : (D ∩ f ⁻¹' {y}).ncard = d

theorem winding_log {y : ℂ} (hd : 0 < d) (ho : IsOpen D) (hs : IsSimplyConnected D)
    (hf : DifferentiableOn ℂ f D) (h : Fiber f D y d)
    (hy : y ∈ B) (ha : ∀ z ∈ D, f z ∈ B ↔ z ∈ A)
    (X : Exterior A) :
    ∃ l : ℂ → ℂ, ContinuousOn l D ∧ ∃ T : ℂ → ℂ, ContinuousOn T unitBall ∧
      ∀ w ∈ puncturedBall, X.point w ∈ D →
        Complex.exp (T w + l (X.point w)) = (f (X.point w) - y) * w^d := by
  classical
  have ht : (D ∩ f ⁻¹' {y}).Finite := finite_of_ncard_ne_zero (h.card.symm ▸ hd.ne')
  let S := ht.toFinset
  have hm (x : ℂ) : x ∈ S ↔ x ∈ D ∧ f x = y := by simp [S]
  have hc : S.card = d := by rw [← h.card,ncard_eq_toFinset_card _ ht]
  have hin (x : ℂ) (hx : x ∈ S) : x ∈ A :=
    (ha _ ((hm _).mp hx).1).mp (by rwa [((hm x).mp hx).2])
  have hg : AnalyticOnNhd ℂ (fun z => f z-y) D :=
    fun z hz => (hf.analyticOnNhd ho z hz).sub analyticAt_const
  obtain ⟨l,hl,he⟩ := remove_zeros ho hs (S:=S) hg (fun x hx => ((hm x).mp hx).1)
    (fun z hz => by simp [hm,hz,sub_eq_zero])
    (fun x hx => by
      rw [deriv_sub_const]
      exact h.regular _ ((hm _).mp hx).1 ((hm _).mp hx).2)
  choose! L hL heL using fun x hx => X.logPole (hin x hx)
  refine ⟨l,hl,fun w => ∑ x ∈ S, L x w,continuousOn_finsetSum S hL,fun w hw hw' => ?_⟩
  rw [Complex.exp_add,Complex.exp_sum,he _ hw',Finset.prod_congr (s₂:=S) rfl
    (fun x hx => heL x hx w hw),Finset.prod_mul_distrib,Finset.prod_const,hc]
  ring

theorem outer_log {y : ℂ} (hd : 0 < d) (ho : IsOpen D) (hs : IsSimplyConnected D)
    (hf : DifferentiableOn ℂ f D) (h : Fiber f D y d)
    (hy : y ∈ B) (ha : ∀ z ∈ D, f z ∈ B ↔ z ∈ A)
    (X : Exterior A) (Y : Exterior B) (hr : 0 < r) (hu : MapsTo X.point (outerBand r) D) :
    ∃ q, AnalyticOnNhd ℂ q (outerBand r) ∧
      ∀ z ∈ outerBand r, z^d * Complex.exp (q z) = Y.coord (f (X.point z)) := by
  obtain ⟨l,hl,T,hT,he⟩ := winding_log hd ho hs hf h hy ha X
  obtain ⟨C,hC,hc⟩ := Y.logPole hy
  let W := Y.coord ∘ f ∘ X.point
  have hh (z) (hz : z ∈ outerBand r) : z ∈ puncturedBall :=
    ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp (hr.trans hz.1)⟩
  have hg (z) (hz : z ∈ outerBand r) : f (X.point z) ∈ Bᶜ :=
    mt (ha _ (hu hz)).mp (X.out (hh z hz)).1
  have hw (z) (hz : z ∈ outerBand r) : W z ∈ puncturedBall := (Y.back (hg z hz)).1
  have hW : AnalyticOnNhd ℂ W (outerBand r) := fun z hz =>
    ((Y.coordA _ (hg z hz)).comp (hf.analyticOnNhd ho _ (hu hz))).comp (X.pointA z (hh z hz))
  let q (z : ℂ) := C (W z) - (T z + l (X.point z))
  have hq : ContinuousOn q (outerBand r) :=
    (hC.comp hW.continuousOn (fun z hz => (hw z hz).1)).sub
      ((hT.mono (fun z hz => (hh z hz).1)).add (hl.comp
        (X.pointA.continuousOn.mono (fun z hz => hh z hz)) hu))
  have heq (z) (hz : z ∈ outerBand r) : Complex.exp (q z) = W z / z^d := by
    have hn : f (X.point z) - y ≠ 0 := sub_ne_zero.mpr fun h => hg z hz (h.symm ▸ hy)
    have h' : Y.point (W z) = f (X.point z) := (Y.back (hg z hz)).2
    unfold q
    rw [Complex.exp_sub,hc _ (hw z hz),he _ (hh z hz) (hu hz),h',mul_div_mul_left _ _ hn]
  refine ⟨q,log_analytic (open_band _) hq ?_,fun z hz => ?_⟩
  · exact (hW.differentiableOn.div (differentiableOn_id.pow d)
      (fun z hz => pow_ne_zero _ (disk_ne (hh z hz)))).congr (fun z hz => heq _ hz)
  · rw [heq z hz,mul_div_cancel₀ _ (pow_ne_zero _ (disk_ne (hh z hz)))]
    rfl

end LeanLibrary.Surgery
