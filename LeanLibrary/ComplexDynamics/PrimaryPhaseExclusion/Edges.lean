module

public import LeanLibrary.ComplexDynamics.PeriodicDiskAvoidance.Result

/-! Part I §4. Excluding the entire union of the first returning phases and its negative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryPhaseExclusion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

open LeanLibrary.ZeroRayBarrier

variable {p : ℕ} {c : ℂ}

open LeanLibrary.PeriodicRayExit

open LeanLibrary.PeriodicDiskAvoidance

open LeanLibrary.UnitFractionSectors LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks
open LeanLibrary.CanonicalRays LeanLibrary.MarkedPrimaryLimb LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SatellitePhases LeanLibrary.TrappedReturn LeanLibrary.ClosedReturnMap
open LeanLibrary.SectorPartition LeanLibrary.CyclicSectors LeanLibrary.PhaseNeighborhoods
variable {rev : Bool} {H U : Set ℂ} {j : ℕ} {q : ℂ}

theorem beta (h : Data a (seriesAt (param a)) σ b C t) : betaPoint (param a)=a := by
  obtain ⟨hl,hf⟩ := beta_lands h.mem
  have he : (betaPoint (param a)-a)*(betaPoint (param a)-(1-a)) = 0 := by
    change betaPoint (param a)^2+param a = _ at hf
    unfold param at hf ⊢
    linear_combination hf
  rcases mul_eq_zero.mp he with hi|hi
  · exact sub_eq_zero.mp hi
  have hm := landing_lower hl (zero_ray_fourth h.mem h.win.shape.up h.series)
  rw [sub_eq_zero.mp hi,sub_im,one_im,h.win.shape.im] at hm
  linarith [h.win.shape.pos]

theorem edges (hp : 1 < p) (rev : Bool) (i : ℕ) :
    edgeAt p rev i^(2^p:ℕ) = edgeAt p rev i := by
  have he (n : ℕ) : edgeAt p rev n = direction (startAngle p rev) ^ (2^n:ℕ) := by
    rw [← direction_mul,edgeAt];push_cast;rfl
  have hk := edge_period hp rev
  rw [he p,he 0,pow_zero,pow_one] at hk
  rw [he i,← pow_mul,mul_comm,pow_mul,hk]

structure Portrait (a : ℂ) (p : ℕ) (rev : Bool) (H : Set ℂ) (σ b C t K : ℝ) : Prop where
  data : Data a (seriesAt (param a)) σ b C t
  large : 3 ≤ p
  time : p*σ ≤ K
  limb : ClosedLimb p rev H
  side : param a ∈ primarySide p rev H

theorem Portrait.period (h : Portrait a p rev H σ b C t K) : 1 < p :=
  lt_of_lt_of_le (by norm_num) h.large

theorem Portrait.upper (h : Portrait a p rev H σ b C t K) :
    0 < (alphaPoint (param a)).im := by
  rw [alphaPoint,beta h.data,sub_im,one_im,h.data.win.shape.im]
  linarith [h.data.win.shape.pos]

theorem Portrait.frontier (h : Portrait a p rev H σ b C t K) (hi : i < p) :
    Disjoint (region a σ (outer b C t K)) (_root_.frontier (primarySector p rev (param a) i)) := by
  have hd := (primary_cycle h.period h.limb h.side).data i hi
  have hu : startEdge p rev i^(2^p:ℕ) = startEdge p rev i := by
    unfold startEdge;split <;> apply edges h.period
  have hv : endEdge p rev i^(2^p:ℕ) = endEdge p rev i := by
    unfold endEdge;split <;> apply edges h.period
  rw [(primary_sector_geometry h.period h.limb h.side i hi).2.2]
  rw [disjoint_left]
  rintro w hw (rfl | (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩))
  · exact h.upper.not_ge hw.1.le
  · exact avoid h.data h.large h.time hd.left.unit
      (fun e => h.upper.not_ge (landing_lower (e ▸ hd.left.landing)
        (zero_ray_fourth h.data.mem h.data.win.shape.up h.data.series))) hu hd.left.landing h.upper hs hw
  exact avoid h.data h.large h.time hd.right.unit
    (fun e => h.upper.not_ge (landing_lower (e ▸ hd.right.landing)
      (zero_ray_fourth h.data.mem h.data.win.shape.up h.data.series))) hv hd.right.landing h.upper hs hw

end LeanLibrary.PrimaryPhaseExclusion
