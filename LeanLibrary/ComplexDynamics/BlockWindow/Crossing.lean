module

public import LeanLibrary.ComplexDynamics.BlockWindow.Orientation

/-! BlockWindow — Crossing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockWindow

open LeanLibrary.TraceBarrier LeanLibrary.BoundedTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ}

/-- A single trace works for all finite tails. The trace may touch the
real line at other points outside the open interval (-1,1). -/
def Crossing (Q : ℂ → ℂ) (C : ℝ) :=
  ∃ (S : Set ℂ) (u v : ℂ), Barrier S 0 u v ∧ u.re ≤ -1 ∧ 1 ≤ v.re ∧
    (∀ z ∈ S, z.im = 0 → 1 ≤ |z.re|) ∧ (∀ z ∈ S, ‖z‖ ≤ C) ∧
    ∀ z ∈ S, z.im < 0 → Q z ∉ baseSet

theorem shift (ht : Barrier S 0 u v) (hu : u.re ≤ -1) (hv : 1 ≤ v.re)
    (hs : ∀ z ∈ S, z.im = 0 → 1 ≤ |z.re|) (hw : Valid W) :
    Barrier S (offset W) u v := by
  have hx : |(offset W).re| < 1 :=
    (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp (center_inside hw))
  have hi : (offset W).im = 0 := by simp [offset]
  refine ⟨ht.compact,ht.connected,ht.left,ht.right,ht.left_im.trans hi.symm,
    ht.right_im.trans hi.symm,hu.trans_lt (abs_lt.mp hx).1,(abs_lt.mp hx).2.trans_le hv,
    fun z hz => (ht.below z hz).trans_eq hi.symm,fun hz => hx.not_ge (hs _ hz hi)⟩

theorem transported (hl : Valid L) (hw : Valid W) (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|)
    (ht : Crossing (P ∘ window L m) C) :
    Trace P (offset (L ++ m::W))
      (5*C*(size W:ℝ)^2 / (size (L ++ m::W):ℝ)^2) := by
  obtain ⟨b,h⟩ := frame hl m
  obtain ⟨S,u,v,ha,hu,hv,hs,hb,he⟩ := ht
  refine ⟨_,_,_,h.transport hC hm hw (shift ha hu hv hs hw) hb,?_,?_⟩
  · exact image_subset_iff.mpr (fun z hz => h.radius hC hm hw (hb z hz))
  rintro _ ⟨z,hz,rfl⟩ hi
  rw [show (offset (L ++ m :: W)).im = 0 by simp [offset],h.below (far hC hm (hb z hz))] at hi
  exact he _ hz hi

theorem order_lower (hl : Valid L) (hw : Valid W) (hm : 2 ≤ |(m:ℝ)|) :
    (|(m:ℝ)| - 2)^2 * (size W:ℝ)^2 ≤ (size (L ++ m::W):ℝ)^2 := by
  obtain ⟨b,h⟩ := frame hl m
  have hy : ‖offset W‖ < 1 := mem_ball_zero_iff.mp (center_inside hw)
  have he := norm_sub_norm_le (m:ℂ) b
  rw [norm_intCast] at he
  have h₁ : |(m:ℝ)| - 2 ≤ ‖(m:ℂ)-b-offset W‖ := by
    linarith [norm_sub_norm_le ((m:ℂ)-b) (offset W),h.small]
  have h₂ : (1:ℝ) ≤ size L := by exact_mod_cast (show 1 ≤ size L from (ratio L).den_pos)
  rw [h.order_sq hm hw]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) h₁ 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h₂))) (sq_nonneg _)

end LeanLibrary.BlockWindow
