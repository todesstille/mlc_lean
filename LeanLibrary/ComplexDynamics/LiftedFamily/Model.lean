module

public import LeanLibrary.ComplexDynamics.LiftedFamily.Affine

/-! Periodic returns of any marked family transported to the base quadratic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftedFamily

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The parameter α is in the first log-multiplier plane throughout.
Physical multiple returns are allowed in the transfer statement. -/
structure Model (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (r : ℝ) (α : ℂ → ℂ) : Prop where
  disk : DiskFamily F Ω r
  angles : SmallAngles r
  analytic : AnalyticOnNhd ℂ α (ball 0 r)
  injective : InjOn α (ball 0 r)
  transfer : ∀ u ∈ ball (0:ℂ) r, ∀ {x n}, PeriodicLift.Returns (twist (F u) (turn u))
    (source (Ω u) u) x n → Occurs (param (α u)) (deriv ((twist (F u) (turn u))^[n]) x)

theorem initial (hr : SmallAngles r) :
    Model (fun _ => Qzero) (fun _ => univ) r id :=
  ⟨quadratic_family _,hr,fun _ _ => analyticAt_id,injOn_id _,fun _ _ _ _ h => quadratic_occurs h⟩

theorem Model.advance (d : Model F Ω r α) (e : Step F Ω r s m G Φ l μ C) :
    Model G (domains Φ) r (α ∘ parameter F r s m) := by
  let A := parameter F r s m
  have hm : MapsTo A (ball 0 r) (ball 0 r) :=
    fun _ hv => ball_subset_ball (half_le_self d.angles.pos.le) (e.chart.maps hv)
  refine ⟨e.next,d.angles,d.analytic.comp e.chart.analytic hm,d.injective.comp e.chart.injective hm,?_⟩
  intro v hv x n hx
  obtain ⟨_,_,_,hz⟩ := e.physical hv
  obtain ⟨y,τ,ht,hpos,hc,he⟩ := hz.periodic _ _ hx
  rw [← he]
  exact d.transfer _ (hm hv) ⟨hpos,fun _ hi => ht.path _ hi.le,hc⟩

theorem fixed_inside (hr : SmallAngles r) (hf : Based f S)
    (hu : u ∈ ball (0:ℂ) r) (hu' : ‖u‖ < 1/300) :
    fixedPt f u ∈ source S u := by
  apply hf.contains
  rw [mem_ball_zero_iff,norm_mul]
  have hb : ‖turn u‖ ≤ 2 := by
    linarith [norm_sub_norm_le (turn u) 1,norm_one (α := ℂ),hr.upper u hu]
  have ht := (point_size hr hf.base hu).2
  nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (fixedPt f u))]

theorem Model.second_occurs (d : Model F Ω r α)
    (hu : u ∈ ball (0:ℂ) r) (hu' : ‖u‖ < 1/300) (hn : u ≠ 0) :
    Occurs (param (α u)) (turn (betaFamily F u)) := by
  have hf := d.disk.based _ hu
  obtain ⟨_,_,hx,hfixed,hd,_⟩ := rotation_data d.angles hf.base hu hn
  change Occurs _ (turn (beta (F u) u))
  rw [← hd,← iterate_one (twist (F u) (turn u))]
  apply d.transfer _ hu
  refine ⟨Nat.one_pos,?_,hfixed⟩
  intro i hi
  rw [show i = 0 by omega,iterate_zero_apply]
  exact ⟨fixed_inside d.angles hf hu hu',hx⟩

end LeanLibrary.LiftedFamily
