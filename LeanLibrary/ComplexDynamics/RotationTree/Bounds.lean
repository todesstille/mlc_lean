module

public import LeanLibrary.ComplexDynamics.RotationTree.Attachment

/-! Explicit chord distortion for an entire block and an inverse second rotation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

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

theorem radius_pos (hr : SmallAngles r) : 0 < targetR r ∧ targetR r < 1/2 :=
  ⟨target_pos hr.pos,by unfold targetR scaleR;linarith [hr.small]⟩

theorem inverse_bounds (h : RotationInverse.Branch f g r)
    (hx : x ∈ ball (0:ℂ) (targetR r)) (hy : y ∈ ball (0:ℂ) (targetR r)) :
    ‖g x - g y‖ ≤ 5/4 * ‖x-y‖ ∧ ‖x-y‖ ≤ 4/3 * ‖g x-g y‖ := by
  let T (u : ℂ) := g u + u
  have hd (u) (hu : u ∈ ball (0:ℂ) (targetR r)) :
      HasDerivAt T (deriv g u + 1) u :=
    (h.analytic _ hu).differentiableAt.hasDerivAt.add (hasDerivAt_id' u)
  have he (u) (hu : u ∈ ball (0:ℂ) (targetR r)) : ‖deriv T u‖ ≤ 1/4 := by
    rw [(hd _ hu).deriv]
    have hr := h.pos
    refine (h.slope _ hu).trans ?_
    have ht := mem_ball_zero_iff.mp hu
    unfold targetR scaleR at ht
    unfold lossR
    field_simp
    linarith
  have hh := (convex_ball (0:ℂ) (targetR r)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) he hy hx
  have h₁ := norm_sub_norm_le (g x-g y) (-(x-y))
  have h₂ := norm_sub_norm_le (-(x-y)) (g x-g y)
  rw [norm_sub_rev (-(x-y)) (g x-g y)] at h₂
  rw [norm_neg,sub_neg_eq_add,show g x-g y+(x-y) = T x-T y by unfold T;ring] at h₁ h₂
  constructor <;> linarith

theorem fraction_range (hK : 2 ≤ K) (hr : 0 < r) (ht : 1+1/r ≤ K)
    (hw : LargeList K (m::L)) (hx : x ∈ ball (0:ℂ) 1) :
    fractions (m::L) x ∈ ball (0:ℂ) r := by
  have he := (small_first hK hr ht hw).1
  have hu := mem_ball_zero_iff.mp (maps (valid_cons.mp he).2 hx)
  have hc := norm_sub_norm_le (m:ℂ) (fractions L x)
  rw [norm_intCast] at hc
  have hb : 1/r < ‖(m:ℂ)-fractions L x‖ := by linarith [hw m (by simp)]
  rw [fractions,comp_apply,fraction,mem_ball_zero_iff,norm_inv]
  rw [one_div] at hb
  exact (inv_lt_comm₀ (by exact (inv_pos.mpr hr).trans hb) hr).mpr hb

def BlockMap (F : ℂ → ℂ → ℂ) (r : ℝ) (w : List ℤ) := fractions w ∘ chi F r

theorem block_bounds (d : Model F Ω r α) (hw : Valid L)
    (hx : x ∈ ball (0:ℂ) (targetR r)) (hy : y ∈ ball (0:ℂ) (targetR r)) :
    let a := ‖BlockMap F r L x - BlockMap F r L y‖ * (size L:ℝ)^2
    a ≤ 2*‖x-y‖ ∧ ‖x-y‖ ≤ 2*a := by
  intro a
  have h := (inverse_data d.inverse).1
  have hi {v} (hv : v ∈ ball (0:ℂ) (targetR r)) :
      chi F r v ∈ closedBall (0:ℂ) (1/100) :=
    ball_subset_closedBall (ball_subset_ball d.angles.small (h hv))
  obtain ⟨hl,hu⟩ := distortion hw (by norm_num : (1:ℝ)/100 < 1) (hi hx) (hi hy)
  obtain ⟨h₁,h₂⟩ := inverse_bounds d.inverse hx hy
  unfold a BlockMap
  simp only [comp_apply]
  constructor <;> linarith [norm_nonneg (x-y)]

end LeanLibrary.RotationTree
