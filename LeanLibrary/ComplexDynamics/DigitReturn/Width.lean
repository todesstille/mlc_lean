module

public import LeanLibrary.ComplexDynamics.DigitReturn.Chart

/-! Uniform width and exact congruence, including the integer displacement. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DigitReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem Change.width (d : Change F r s m A) (hs : Sign s) (hv : v ∈ ball (0:ℂ) r) :
    |(|(A v)⁻¹.re| - |(m:ℝ)|)| ≤ 2*errDigit r := by
  have he := (abs_re_le_norm _).trans (d.reciprocal _ hv)
  have he' := (abs_abs_sub_abs_le_abs_sub _ _).trans (show
    |(A v)⁻¹.re-(s*m).re| ≤ 2*errDigit r by rwa [sub_re] at he)
  rcases hs with rfl|rfl <;> simpa using he'

theorem integral_period (v : ℂ) (m : ℤ) : turn (v-m) = turn v := by
  have ht : turn m = 1 := by
    rw [turn,mul_comm]
    exact exp_int_mul_two_pi_mul_I _
  rw [turn,mul_sub,Complex.exp_sub,show Complex.exp (kappa*m) = 1 from ht,div_one]
  rfl

theorem Change.turn_output (d : Change F r s m A) (hv : v ∈ ball (0:ℂ) r) :
    turn (-angle (F (A v)) (A v) s) = turn v := by
  rw [d.output _ hv,integral_period]

theorem Change.inputs (d : Change F r s m A) (hr : SmallAngles r)
    (hf : HolomorphicBase F r) (ho : ∀ u ∈ ball (0:ℂ) r, Based (F u) (Ω u)) (hd : r/2 ≤ δ) :
    Inputs (F ∘ A) (Ω ∘ A) A (ball 0 r) δ := by
  have hm : MapsTo A (ball 0 r) (ball 0 r) :=
    fun _ hv => ball_subset_ball (half_le_self hr.pos.le) (d.maps hv)
  refine ⟨isOpen_ball,fun _ hv => ho _ (hm hv),?_,d.analytic,
    fun _ hv => ball_subset_ball hd (d.maps hv),d.sectorial⟩
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  exact (hf.joint (A p,z) ⟨hm hp,hz⟩).comp (f := fun q : ℂ × ℂ => (A q.1,q.2))
    (((d.analytic p hp).comp (x := (p,z)) (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)

theorem shrink (hr : SmallAngles r) (hd : 0 < δ) (hle : δ ≤ r) : SmallAngles δ :=
  ⟨hd,hle.trans hr.small,fun _ ha => hr.range (ball_subset_ball hle ha),
    fun _ ha => hr.lower _ (ball_subset_ball hle ha),
    fun _ ha => hr.upper _ (ball_subset_ball hle ha)⟩

end LeanLibrary.DigitReturn
