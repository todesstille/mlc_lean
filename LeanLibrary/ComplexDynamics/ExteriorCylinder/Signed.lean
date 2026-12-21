module

public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Base

public import LeanLibrary.ComplexDynamics.RotationSheets.Result
public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

/-! ExteriorCylinder — Signed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCylinder

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights

def surface (Y : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) :=
  if 0 < a.re then Y h V a s else mirror (opposite Y h V a s)

def output (Y : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (E : Set ℂ) :=
  if 0 < a.re then imageSet (Y h V a s) s E
  else reflectSet (imageSet (opposite Y h V a s) s (reflectSet E))

def project (a s w : ℂ) :=
  if 0 < a.re then criticalValue * cylinder s w
  else conj (criticalValue * cylinder s (conj w))

theorem right (e : Pick d l μ C δ L R Y)
    (hf : Based h V) (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re)
    (hs : Sign s) (hμ : 2 < μ)
    (hx : Exterior (twist h (turn a)) (source V a) E P) :
    Exterior (twist (ParabolicReturn.restriction (R h V a s)) (turn (-angle h a s)))
      (source (R h V a s '' domainV) (-angle h a s)) (imageSet (Y h V a s) s E) P ∧
    ∀ w ∈ OrbitComparison.band (a⁻¹.re-C+1),
      criticalValue * cylinder s w ∈ imageSet (Y h V a s) s E ↔ Y h V a s w ∈ E := by
  obtain ⟨he,hp⟩ := e.descend hf ha hn hr hs hμ hx
  exact ⟨he.restrict (CylinderOrbit.domain_sub_region _ _),hp⟩

theorem descend (e : Pick d l μ C δ L R Y) (hf : Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hw : turn a ∈ FixedPointSplitting.window)
    (ht : sector a) (hs : Sign s) (hμ : 2 < μ)
    (hx : Exterior (twist h (turn a)) (source V a) E P) :
    Exterior (twist (SignedFamily.base R h V a s) (turn (-angle h a s)))
      (source (coordinate R h V a s '' domainV) (-angle h a s)) (output Y h V a s E) P ∧
    ∀ w ∈ OrbitComparison.band (|a⁻¹.re|-C+1),
      project a s w ∈ output Y h V a s E ↔ surface Y h V a s w ∈ E := by
  obtain ⟨hn,hs'⟩ := ht
  by_cases hr : 0 < a.re
  · have hb : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hr.le (normSq_nonneg a)
    rw [abs_of_pos hr] at hs'
    simpa only [SignedFamily.base,coordinate,output,surface,project,ite_eq_left hr,abs_of_nonneg hb]
      using right e hf ha hn hs' hs hμ hx
  have hb : a⁻¹.re ≤ 0 := by
    rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (normSq_nonneg a)
  rw [abs_of_nonpos (le_of_not_gt hr)] at hs'
  obtain ⟨he,hp⟩ := right e (mirror_based hf)
    (a := angleMirror a) (by simpa [angleMirror,mem_ball_zero_iff] using ha)
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hs') hs hμ (flip hx)
  have he' := flip he
  rw [mirror_image,mirror_angle hf.base hw,
    show angleMirror (-angleMirror (angle h a s)) = -angle h a s by simp [angleMirror]] at he'
  simp only [SignedFamily.base,coordinate,output,surface,project,ite_eq_right hr,opposite,
    abs_of_nonpos hb,← mirror_reciprocal]
  refine ⟨he',?_⟩
  intro w hv
  simpa only [reflectSet,mem_ofPred_eq,starRingEnd_self_apply,mirror] using
    hp (conj w) ⟨by simpa [AttractingSector.target] using hv.1,by simpa using hv.2⟩

end LeanLibrary.ExteriorCylinder
