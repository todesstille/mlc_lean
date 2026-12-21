module

public import LeanLibrary.ComplexDynamics.MovingMark.Uniform

/-! Univalent families have continuously and analytically moving marked points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingMark

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.CriticalTransit LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {F H : ℂ → ℂ → ℂ} {U V : Set ℂ} {p q : ℂ} {y b : ℂ → ℂ} {M : ℝ}

theorem disk_cover (d : Disk f w R) (hx : ‖x-f w‖ < R*‖deriv f w‖/4) :
    x ∈ f '' ball w R := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr d.positive.ne') d.regular
  have ht : (x-f w)/((R:ℂ)*deriv f w) ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn),norm_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos d.positive]
    linarith
  obtain ⟨v,hv,he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht d.schlicht ht
  exact ⟨_,(rescale_maps (w := w) d.positive).1 hv,sub_left_inj.mp ((div_left_inj₀ hn).mp he)⟩

theorem Bounded.continuous_mark (m : Bounded F U V M) (hp : p ∈ U)
    (hi : ∀ q ∈ U, InjOn (F q) V) (hy : MapsTo y U V)
    (he : ∀ q ∈ U, F q (y q) = b q) (hb : ContinuousAt b p) :
    ContinuousAt y p := by
  have hx := hy hp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (m.domain.mem_nhds hx) (ball_mem_nhds (y p) hε))
  have hd (q : ℂ) (hq : q ∈ U) : Disk (F q) (y p) r :=
    ⟨hr,(m.horizontal _ hq).mono (hu.trans inter_subset_left),(hi _ hq).mono (hu.trans inter_subset_left)⟩
  have hl := (hb.tendsto.sub (m.vertical _ hx _ hp).continuousAt.tendsto).norm
  have ht := ((((m.uniform_deriv hp).tendsto_at hx).norm).const_mul r).div_const 4
  have hs : ‖b p-F p (y p)‖ < r * ‖deriv (F p) (y p)‖ / 4 := by
    rw [he p hp,sub_self,norm_zero]
    exact div_pos (mul_pos hr (norm_pos_iff.mpr (hd _ hp).regular)) (by norm_num)
  filter_upwards [m.parameters.mem_nhds hp,hl.eventually_lt ht hs] with q hq hq'
  obtain ⟨v,hv,he'⟩ := disk_cover (hd q hq) hq'
  have hu' := hu hv
  rw [← hi q hq hu'.1 (hy hq) (he'.trans (he q hq).symm)]
  exact hu'.2

theorem dslope_identity (f : ℂ → ℂ) (x w : ℂ) : dslope f x w*(w-x) = f w-f x := by
  by_cases hn : w = x
  · simp [hn]
  rw [dslope_of_ne _ hn,slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]

theorem Bounded.analytic_mark (m : Bounded F U V M)
    (hi : ∀ q ∈ U, InjOn (F q) V) (hy : MapsTo y U V)
    (he : ∀ q ∈ U, F q (y q) = b q) (hb : AnalyticOnNhd ℂ b U) :
    AnalyticOnNhd ℂ y U := by
  refine DifferentiableOn.analyticOnNhd ?_ m.parameters
  intro p hp
  have hx := hy hp
  have hc := m.continuous_mark hp hi hy he (hb _ hp).continuousAt
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (m.horizontal _ hp _ hx)).mp
    ⟨_,m.domain.mem_nhds hx,hi _ hp⟩
  have ht := m.slopes hp hx hc
  have hv := ((hb _ hp).differentiableAt.sub (m.vertical _ hx _ hp).differentiableAt).hasDerivAt
  have hf := (hasDerivAt_iff_tendsto_slope.mp hv).div (ht.mono_left nhdsWithin_le_nhds) hd
  refine (hasDerivAt_iff_tendsto_slope.mpr (hf.congr' ?_)).differentiableAt.differentiableWithinAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (m.parameters.mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (ht.eventually_ne hd)] with q hq hq'
  change dslope (F q) (y p) (y q) ≠ 0 at hq'
  simp only [Pi.div_apply,slope_def_field,Pi.sub_apply,he _ hp,sub_self,sub_zero]
  rw [← he q hq,← dslope_identity,div_right_comm,mul_div_cancel_left₀ _ hq']

theorem Bounded.along (m : Bounded F U V M) (hy : MapsTo y U V) (ha : AnalyticOnNhd ℂ y U) :
    AnalyticOnNhd ℂ (fun p => F p (y p)) U := by
  refine DifferentiableOn.analyticOnNhd ?_ m.parameters
  intro p hp
  have hx := hy hp
  have ht := m.slopes hp hx (ha _ hp).continuousAt
  have hv := hasDerivAt_iff_tendsto_slope.mp (m.vertical _ hx _ hp).differentiableAt.hasDerivAt
  have hu := hasDerivAt_iff_tendsto_slope.mp (ha _ hp).differentiableAt.hasDerivAt
  have hf := hv.add ((ht.mono_left nhdsWithin_le_nhds).mul hu)
  refine (hasDerivAt_iff_tendsto_slope.mpr (hf.congr' ?_)).differentiableAt.differentiableWithinAt
  filter_upwards with q
  simp only [slope_def_field]
  rw [← mul_div_assoc,dslope_identity,← add_div]
  ring

end LeanLibrary.MovingMark
