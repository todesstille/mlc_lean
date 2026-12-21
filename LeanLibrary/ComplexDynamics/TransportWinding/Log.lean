module

public import LeanLibrary.ComplexDynamics.TransportWinding.Estimate

/-! TransportWinding — Log. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransportWinding
open LeanLibrary.PassageLog
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

def ratioAt (h Z : ℂ → ℂ) (b w x : ℂ) :=
  multiplierAt h b x / slopeMap h (Z w)

def stepLog (h Z : ℂ → ℂ) (b w x : ℂ) :=
  Complex.log (ratioAt h Z b w x) +
  (Complex.log (Z (w+1) / criticalValue) - Complex.log (Z w / criticalValue))

theorem reference_slit (hl : PetalMotion.Label h Z) (hw : w ∈ target) :
    Z w / criticalValue ∈ slitPlane := by
  obtain ⟨g,j,_,hj,rfl⟩ := hl.shape
  exact avoids_slit (Y := MarkedStrip.physical j) hj hw (by simp)

theorem multiple (hh : h ∈ baseClass) (b x : ℂ) :
    x*multiplierAt h b x = twist h b x := by
  rw [multiplierAt,← mul_assoc,mul_comm x b,slope_product (base_data hh),twist]

theorem ratio_slit (hh : h ∈ baseClass) (hl : Reference h Z) (hw : w ∈ target)
    (hb : ‖b-1‖ < allowance) (hx : ‖x-Z w‖ < allowance) :
    ratioAt h Z b w x ∈ slitPlane := by
  have he : ‖ratioAt h Z b w x-1‖ < 1/2 := (estimate hh hl hw hb hx).1
  have ht := (abs_lt.mp ((abs_re_le_norm _).trans_lt he)).1
  rw [sub_re,one_re] at ht
  exact mem_slitPlane_iff.mpr (.inl (by linarith))

theorem ratio_eq (hh : h ∈ baseClass) (hl : PetalMotion.Label h Z) (hw : w ∈ target)
    (hb : ‖b-1‖ < allowance) (hx : ‖x-Z w‖ < allowance) :
    Complex.exp (stepLog h Z b w x) = multiplierAt h b x := by
  have h₀ : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hw' : w+1 ∈ target := by simpa using nat_target hw 1
  have ht := reference_lower hh hl.toReference hw
  have hs : slopeMap h (Z w) ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [stepLog,Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (slitPlane_ne_zero (ratio_slit hh hl.toReference hw hb hx)),
      Complex.exp_log (slitPlane_ne_zero (reference_slit hl hw')),
      Complex.exp_log (slitPlane_ne_zero (reference_slit hl hw)),
      div_div_div_cancel_right₀ h₀,← hl.add w hw,← slope_product (base_data hh),
      mul_div_cancel_left₀ _ (hl.small w hw).1,ratioAt,div_mul_cancel₀ _ hs]

theorem step_bound (hh : h ∈ baseClass) (hl : PetalMotion.Label h Z) (hw : w ∈ target)
    (hb : ‖b-1‖ < allowance) (hx : ‖x-Z w‖ < allowance) :
    ‖stepLog h Z b w x‖ ≤ 3000 := by
  let L := stepLog h Z b w x
  obtain ⟨_,h₁,h₂⟩ := estimate hh hl.toReference hw hb hx
  have he : Real.exp L.re = ‖multiplierAt h b x‖ :=
    (Complex.norm_exp _).symm.trans (congrArg norm (ratio_eq hh hl hw hb hx))
  have hr : |L.re| ≤ 2600 := by
    have hu := Real.add_one_le_exp (-L.re)
    rw [Real.exp_neg,he] at hu
    have hv : ‖multiplierAt h b x‖⁻¹ ≤ 72 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by rw [← one_div];exact h₁)
    exact abs_le.mpr ⟨by linarith, by linarith [Real.add_one_le_exp L.re]⟩
  have hi : |L.im| ≤ 3*Real.pi := by
    unfold L stepLog
    rw [add_im,sub_im,Complex.log_im,Complex.log_im,Complex.log_im]
    exact (abs_add_le _ _).trans ((add_le_add (Complex.abs_arg_le_pi _)
      ((abs_sub _ _).trans (add_le_add (Complex.abs_arg_le_pi _)
      (Complex.abs_arg_le_pi _)))).trans (by linarith))
  change ‖L‖ ≤ _
  linarith [norm_le_abs_re_add_abs_im L,Real.pi_lt_four]

end LeanLibrary.TransportWinding
