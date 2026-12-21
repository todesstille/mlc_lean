module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Result

public import LeanLibrary.ComplexDynamics.RotationSheets.Result
public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

/-! External sets and their physical representatives for signed parameter changes. -/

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

/-- The base level is defined on the whole dynamical plane. -/
def start (a : ℂ) : Set ℂ := {z | potential (param a) (affine a z) ≠ 0}

theorem initial (a : ℂ) :
    Exterior (twist Qzero (turn a)) (source univ a) (start a) (a ∉ baseSet) := by
  constructor
  · have hc : Continuous (affine a) := continuous_iff_continuousAt.mpr fun z =>
      (affine_deriv a z).continuousAt
    exact isOpen_ne_fun ((continuous_potential _).comp hc) continuous_const
  · intro x _
    have hh := quadratic_height (param a) (affine a x) 1
    rw [iterate_one,pow_one] at hh
    simp only [start,mem_ofPred_eq,affine_conjugacy a x,hh,mul_ne_zero_iff,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,true_and]
  change potential (param a) (affine a criticalValue) ≠ 0 ↔ param a ∉ mandelbrotSet
  rw [affine_critical]
  exact not_congr (height_membership (param a))

theorem reflect (e : Exterior h V E P) : Exterior (mirror h) (reflectSet V) (reflectSet E) P := by
  refine ⟨open_reflect e.opens,?_,?_⟩
  · intro x hx
    change conj (mirror h x) ∈ E ↔ conj x ∈ E
    rw [mirror,starRingEnd_self_apply]
    exact e.inv _ hx
  change conj criticalValue ∈ E ↔ P
  rw [ReflectedLift.value_real]
  exact e.mark

theorem flip (e : Exterior (twist h (turn a)) (source V a) E P) :
    Exterior (twist (mirror h) (turn (angleMirror a)))
      (source (reflectSet V) (angleMirror a)) (reflectSet E) P := by
  have he := reflect e
  rwa [reflected_map,mirror_source] at he

theorem at_mark (e : Exterior h V E P) (ho : ∀ i < n, h^[i] criticalValue ∈ V)
    (hx : h^[n] criticalValue ∈ E) : P :=
  e.mark.mp ((e.inv.orbit ho).mp hx)

end LeanLibrary.ExteriorCylinder
