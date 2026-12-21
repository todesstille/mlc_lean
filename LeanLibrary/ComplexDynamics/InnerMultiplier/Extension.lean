module

public import LeanLibrary.ComplexDynamics.InnerMultiplier.Lift

/-! InnerMultiplier — Extension. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InnerMultiplier

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.SatelliteSector
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.RotationTree LeanLibrary.SchlichtReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

structure Inside (p : ℕ) (D : Set ℂ) (x : ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g disk
  injective : InjOn g disk
  anchor : g 1 = x
  at_one : ContinuousAt g 1
  physical : ∀ w ∈ disk, param (g w) ∈ D ∧ mu p (param (g w)) = w
  center : minimalPeriod (quadraticMap (param (g 0))) 0 = p

theorem extend_cap (hp : 0 < p) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den V θ (D,param (P 0)))
    (d : Node (p*θ.den) D r P) (hr : 0 < r) :
    ∃ g, Inside (p*θ.den) D (P 0) g ∧
      (∀ z ∈ half r, g (turn z) = P z) ∧
      (∀ u ∈ disk, ∀ w ∈ disk, ‖g w-P 0‖ ≤ loss w * (loss u * ‖g u-P 0‖)) := by
  obtain ⟨S,f,e,hf,hi,hr₀⟩ := containing_sheet hp hq hs
  obtain ⟨a,H,rfl,h,he⟩ := d.physical
  have hh : param (P 0) = H 1 := by
    have hu := he (show (0:ℂ) ∈ upper r from ⟨mem_ball_self hr,by simp⟩)
    rwa [comp_apply,comp_apply,turn_jet.2.1] at hu
  obtain ⟨ha,hj⟩ := lift_regular e h hi
  have hl (w) (hw : w ∈ disk) : param ((f ∘ H) w) = H w := e.inverse _ (hi (h.inside.backward hw))
  refine ⟨f ∘ H,⟨ha,hj,?_,?_,?_,?_⟩,?_,fun _ hu _ hw => lift_bounds e h hi hh hu hw⟩
  · rw [comp_apply,← hh,hf]
  · rw [hh] at hr₀
    exact (e.continuous _ hr₀).comp
      (h.analytic _ (show (1:ℂ) ∈ closedDisk from mem_closedBall_zero_iff.mpr norm_one.le)).continuousAt
  · intro w hw
    rw [hl _ hw]
    exact ⟨h.inside.backward hw,h.inside.right hw⟩
  · have hz : (0:ℂ) ∈ disk := mem_ball_self zero_lt_one
    rw [hl _ hz]
    exact (critical_center d.period (h.inside.locus_subset (h.inside.backward hz))
      (fun _ hw => mu_eq hw)).mp (h.inside.right hz)
  intro z hz
  obtain ⟨hc,hm⟩ := d.part hr
  have hx : P 0 ∈ f '' S := ⟨_,hr₀,hf⟩
  have hu := e.includes hc.isPreconnected (fun _ hy => hi (hm hy)) (meets_center d hr) hx
  have ht := he (show z ∈ upper r from ⟨hz.1,(show 0 < z.im from hz.2).le⟩)
  rw [comp_apply,comp_apply] at ht
  rw [comp_apply,← ht]
  exact (e.on_sheet (hu (mem_image_of_mem _ hz))).2

def factor (r : ℝ) : ℝ := loss (turn ((r/2:ℝ) * (I:ℂ))) * r

theorem factor_pos (hr : 0 < r) : 0 < factor r := mul_pos (loss_pos _) hr

theorem bound (hp : 0 < p) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den V θ (D,param (P 0)))
    (d : Node (p*θ.den) D r P) (hr : 0 < r) (hb : Bounds P r (p*θ.den) n) :
    ∃ g, Inside (p*θ.den) D (P 0) g ∧
      (∀ z ∈ half r, g (turn z) = P z) ∧
      ∀ w ∈ disk, ‖g w-P 0‖ * ((p*θ.den:ℕ):ℝ)^2 ≤ loss w * factor r * 2^n := by
  obtain ⟨g,hg,he,hu⟩ := extend_cap hp hq hs d hr
  refine ⟨g,hg,he,fun w hw => ?_⟩
  have hm := point hr
  have ht := hu _ (turn_inside hm.2) w hw
  rw [he _ hm] at ht
  have hi := (hb _ hm.1 _ (mem_ball_self hr)).1
  rw [sub_zero] at hi
  have hn := mem_ball_zero_iff.mp hm.1
  apply le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  simp only [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hn.le (by positivity))) (loss_pos _).le) (loss_pos _).le) ?_
  exact le_of_eq (by unfold factor;ring)

end LeanLibrary.InnerMultiplier
