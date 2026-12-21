module

public import LeanLibrary.ComplexDynamics.BlockFraction.Distortion

/-! Recognition of a complete signed block at its reduced rational angle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockFraction

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem exact_block {R : ℝ} (hp : 0 < p) (e : Extends p a H)
    (e' : Extends (p * (ratio (m::L)).den) a₀ J)
    (hw : Valid (m::L)) (he : J 1 = H (turn (offset (m::L))))
    (hP : AnalyticOnNhd ℂ P (ball 0 R)) (hu : offset (m::L) ∈ ball (0:ℂ) R)
    (hh : EqOn (param ∘ P) (H ∘ turn) (upper R))
    (d : Model F Ω r (P ∘ fractions (m::L))) :
    EqOn (param ∘ gamma F r (P ∘ fractions (m::L))) (J ∘ turn) (upper (targetR r)) := by
  have hr : IsPrimitiveRoot (turn (offset (m::L))) (ratio (m::L)).den :=
    RationalAttachments.angle_order _
  exact recognize hp (order hw) e e' hr he hP hu (ratCast_im _) hh
    (center _) (derivative hw) d

theorem small_first (hK : 2 ≤ K) (hr : 0 < r) (ht : 1+1/r ≤ K)
    (hw : LargeList K (m::L)) :
    Valid (m::L) ∧ offset (m::L) ∈ ball (0:ℂ) r := by
  have he : Valid (m::L) := fun _ h => hK.trans (hw _ h).le
  refine ⟨he,?_⟩
  have hu := mem_ball_zero_iff.mp (center_inside (valid_cons.mp he).2)
  have hc := norm_sub_norm_le (m:ℂ) (ratio L:ℂ)
  rw [norm_intCast] at hc
  have hb : 1/r < ‖(m:ℂ)-(ratio L:ℂ)‖ := by linarith [hw m (by simp)]
  rw [offset,ratio,Rat.cast_inv,Rat.cast_sub,Rat.cast_intCast,mem_ball_zero_iff,norm_inv]
  rw [one_div] at hb
  exact (inv_lt_comm₀ (by exact (inv_pos.mpr hr).trans hb) hr).mpr hb

end LeanLibrary.BlockFraction
