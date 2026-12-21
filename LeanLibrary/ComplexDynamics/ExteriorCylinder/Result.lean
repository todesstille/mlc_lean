module

public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Carry

public import LeanLibrary.ComplexDynamics.RotationSheets.Result
public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

/-! ExteriorCylinder — Result. -/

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
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

theorem settings :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, 2 < μ →
      ∃ δ > 0, ∃ d L R Y r K, Settings d L R Y l μ C δ r K := by
  obtain ⟨C,hC,h⟩ := coherent
  obtain ⟨ε,hε,hw⟩ := window_radius
  obtain ⟨a,ha⟩ := angle_radius
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl μ hμ
  obtain ⟨δ,hδ,d,L,R,Y,b⟩ := hl μ
  let r := min a (min δ ε)
  have hr := shrink ha (show 0 < r by unfold r;exact lt_min ha.pos (lt_min hδ hε))
    (min_le_left _ _)
  have hu : r/2 ≤ min δ ε := (half_le_self hr.pos.le).trans (min_le_right _ _)
  obtain ⟨K,hK⟩ := eventually_large hr.pos
  let k := max 2 (1+1/targetR r)
  refine ⟨δ,hδ,d,L,R,Y,r,max K k,b,hμ,hr,hu.trans (min_le_left ..),
    (ball_subset_ball (hu.trans (min_le_right ..))).trans hw,
    (le_max_left ..).trans (le_max_right K k),(le_max_right ..).trans (le_max_right K k),?_⟩
  intro m hm
  apply hK
  rw [← ofReal_intCast,norm_real,Real.norm_eq_abs]
  exact (le_max_left ..).trans_lt hm

end LeanLibrary.ExteriorCylinder
