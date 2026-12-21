module

public import LeanLibrary.ComplexDynamics.CompactReentry.Ratio

/-! Taking the logarithmic preimage on the sheet translated by one period. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactReentry

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

def sheet (h : ℂ → ℂ) (a z : ℂ) :=
  Complex.log (1-fixedPt h a/z) / (-kappa*a)

theorem sheet_projects (p : Input h a) (hz : z ≠ 0) (hy : 1-fixedPt h a/z ≠ 0) :
    tau a (fixedPt h a) (a⁻¹ + sheet h a z) = z := by
  rw [add_comm,CylinderProjection.period p.nonzero,tau,CylinderProjection.factor,sheet,
    mul_div_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) p.nonzero),Complex.exp_log hy,
    sub_sub_cancel,div_div_eq_mul_div]
  field_simp [distinct p]

theorem sheet_formula (p : Input h a) (hz : z ≠ 0) :
    sheet h a z =
      dslope Complex.log 1 (1-fixedPt h a/z) * (fixedPt h a/a) / (kappa*z) := by
  have he := sub_smul_dslope Complex.log 1 (1-fixedPt h a/z)
  rw [smul_eq_mul,Complex.log_one,sub_zero,sub_right_comm,sub_self,zero_sub] at he
  rw [sheet,← he]
  field_simp [kappa_size.2.2,p.nonzero]

theorem sheet_limit (hf : f ∈ baseClass) (ha : Tendsto α atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, Input (g n) (α n))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0) (hz : z ≠ 0) :
    Joint (fun n => sheet (g n) (α n)) z (-(coeff f * z)⁻¹) ∧
    ∀ᶠ p in along z, tau (α p.1) (fixedPt (g p.1) (α p.1))
      ((α p.1)⁻¹ + sheet (g p.1) (α p.1) p.2) = p.2 := by
  have ht := (ratio_limit hf ha hi hm).comp (index_limit (x := z))
  have hs := (sigma_limit ha hi).comp (index_limit (x := z))
  have hu := (hs.div point_limit hz).const_sub 1
  rw [zero_div,sub_zero] at hu
  have hd := (continuousAt_dslope_same.mpr
    (Complex.hasDerivAt_log one_mem_slitPlane).differentiableAt).tendsto.comp hu
  rw [dslope_same,Complex.deriv_log one_mem_slitPlane,inv_one] at hd
  have hv := (hd.mul ht).div (point_limit.const_mul kappa)
    (mul_ne_zero kappa_size.2.2 hz)
  rw [one_mul,show -kappa / coeff f / (kappa*z) = -(coeff f*z)⁻¹ by
    field_simp [coeff_ne hf,kappa_size.2.2,hz]] at hv
  constructor
  · apply hv.congr'
    filter_upwards [index_limit.eventually hi,point_limit.eventually (eventually_ne_nhds hz)]
      with p hp hx using (sheet_formula hp hx).symm
  filter_upwards [index_limit.eventually hi,point_limit.eventually (eventually_ne_nhds hz),
    hu.eventually (eventually_ne_nhds one_ne_zero)] with p hp hx hy using sheet_projects hp hx hy

end LeanLibrary.CompactReentry
