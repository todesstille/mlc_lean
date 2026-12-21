module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The equation h = b + μ T h on a complex Lp space.
The inverse bound retains the exact dependence on the two operator bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

abbrev PlaneLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure ℂ)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k C : ℝ≥0} {μ b : ℂ → ℂ}

def Source (T : PlaneLp p →L[ℂ] PlaneLp p) (μ b : ℂ → ℂ) (h : PlaneLp p) : Prop :=
  ∀ᵐ z ∂volume, h z = b z + μ z * T h z

theorem solve_source (T : PlaneLp p →L[ℂ] PlaneLp p) (hT : ‖T‖ ≤ C)
    (hk : k*C < 1) (hm : AEStronglyMeasurable μ volume)
    (hμ : ∀ᵐ z ∂volume, ‖μ z‖ ≤ (k:ℝ)) (hb : MemLp b p volume) :
    ∃ h : PlaneLp p, Source T μ b h ∧ ‖h‖ ≤ (eLpNorm b p volume).toReal / (1 - ↑(k*C)) ∧
      ∀ g, Source T μ b g → g = h := by
  have ht := memLp_top_of_bound hm k hμ
  have hu (h : PlaneLp p) : MemLp (b + μ * (T h : ℂ → ℂ)) p volume :=
    hb.add (ht.mul (Lp.memLp (T h)))
  let F : PlaneLp p → PlaneLp p := fun h => (hu h).toLp _
  have he (h : PlaneLp p) : ∀ᵐ z ∂volume, F h z = b z + μ z * T h z := (hu h).coeFn_toLp
  have hF : ContractingWith (k*C) F := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT (x-y)) k.2)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (F x) (F y),Lp.coeFn_sub (T x) (T y),he x,he y,hμ]
      with z h1 h2 hx hy hz
    simp only [h1,h2,Pi.sub_apply,hx,hy,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  let h := hF.fixedPoint F
  have hs : F h = h := hF.fixedPoint_isFixedPt
  refine ⟨h,by have hh := he h; rw [hs] at hh; exact hh,?_,?_⟩
  · have h0 : F 0 = hb.toLp b := by
      apply Lp.ext
      filter_upwards [he 0,hb.coeFn_toLp,Lp.coeFn_zero ℂ p (volume : Measure ℂ)] with z hz hz' hz''
      simp only [hz,hz',map_zero,hz'',Pi.zero_apply,mul_zero,add_zero]
    simpa only [dist_zero_left,h0,Lp.norm_toLp] using hF.dist_le_of_fixedPoint 0 (y:=h) hs
  · intro g hg
    apply hF.fixedPoint_unique
    apply Lp.ext
    filter_upwards [he g,hg] with z h1 h2 using h1.trans h2.symm

end LeanLibrary.Beltrami
