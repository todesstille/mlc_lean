module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Cover
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Size
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Cubic
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Origin
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Quadratic
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Schwarz
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Removal
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Product
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Bound
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Derivative
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Second
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Fixed
public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Multiplier

public section
noncomputable section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

variable {h φ : ℂ → ℂ} {z l : ℂ}

theorem chart_control (r : Represents h φ) (hz : z ∈ ball (0 : ℂ) (1/2)) :
    z ∈ φ '' domainV ∧ AnalyticAt ℂ h z ∧ ‖h z‖ ≤ 648 := by
  obtain ⟨x,hx,rfl⟩ := cover_half r.normal hz
  have hm := diskParam_geometry.2.2 hx
  refine ⟨⟨_,hm,rfl⟩,(analytic_model r hm).1,?_⟩
  have he : h (φ (diskParam x)) = model (diskParam x) := r.equation hm
  rw [he]
  exact model_size (disk_param_size hx)

theorem base_data (hh : h ∈ baseClass) : BaseData h := by
  rcases Set.mem_insert_iff.mp hh with rfl | hm
  · exact quadratic_base
  have hc := lemma_3_10 h hm
  obtain ⟨ψ,hψ,hf⟩ := hm
  have r : Represents h ψ := ⟨hψ,hf⟩
  exact ⟨fun _ hz => (chart_control r hz).2.1,fun _ hz => (chart_control r hz).2.2,
    (origin_data r).1,(origin_data r).2,hc⟩

theorem bound_quotient (hh : h ∈ baseClass) (hz : z ∈ ball (0 : ℂ) (1/2)) :
    ‖slopeMap h z‖ ≤ 1296 :=
  slope_bound (slope_analytic (base_data hh)).2 (slope_product (base_data hh) z)
    (linear_bound (base_data hh) hz)

theorem coefficient_identity (hh : h ∈ baseClass) :
    deriv (deriv h) 0 = 2 * deriv (slopeMap h) 0 := by
  have hb := base_data hh
  have ha := (slope_analytic hb).1 0 (mem_ball_self (by norm_num))
  apply product_second ha
  filter_upwards [ha.eventually_analyticAt] with w hw
  exact product_derivative (slope_product hb) hw

theorem coefficient_bounds (hh : h ∈ baseClass) :
    1 ≤ ‖deriv (slopeMap h) 0‖ ∧ ‖deriv (slopeMap h) 0‖ ≤ 7/2 := by
  have hq := (base_data hh).coefficient
  rw [coefficient_identity hh,norm_mul,Complex.norm_two] at hq
  constructor <;> linarith

theorem fixed_criterion (hh : h ∈ baseClass) (hl : l ≠ 0) (hz : z ≠ 0) :
    twist h l z = z ↔ slopeMap h (l*z) = l⁻¹ :=
  fixed_slope hl hz (slope_product (base_data hh) _)

theorem fixed_derivative (hh : h ∈ baseClass) (hl : l ≠ 0) (hz : z ≠ 0)
    (hm : l*z ∈ ball (0 : ℂ) (1/2)) (he : twist h l z = z) :
    deriv (twist h l) z = 1 + l^2*z * deriv (slopeMap h) (l*z) := by
  have hb := base_data hh
  exact second_multiplier hl (hb.analytic _ hm) ((fixed_criterion hh hl hz).mp he)
    (product_derivative (slope_product hb) ((slope_analytic hb).1 _ hm))

end LeanLibrary.NearParabolicFamily
