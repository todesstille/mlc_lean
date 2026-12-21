module

public import LeanLibrary.ComplexDynamics.SheetAddresses.Binary

/-! SheetAddresses — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetAddresses



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

open LeanLibrary.HalfPlaneSheets
open LeanLibrary.BinaryRayOrder
variable {e f : Family c p M V G} {b b' : Bool}

open LeanLibrary.BinarySheetShift LeanLibrary.RescaledWindows

variable (A : Atlas c p M V G)

/-- All deck carries along a finite address, with the time equation
recorded before reducing modulo the period. -/
theorem carries (d : Family c p M V G) (n : ℕ) :
    ∃ (l : ℕ) (i : ℤ),
      ((up A)^[n] d).val.1 + n = d.val.1 + l*p ∧
      ∀ z ∈ H₊, A.map d z = A.map ((up A)^[n] d) (back (word A d n) z) + l*M + i*vertical := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp [back_zero]⟩
  | succ n ih =>
    obtain ⟨l,i,ht,he⟩ := ih
    let e := (up A)^[n] d
    obtain ⟨j,hj⟩ := prev_link A e
    let k := ((up A e).val.1+1)/p
    have hh : e.val.1 + k*p = (up A e).val.1+1 := by
      rw [hj.time,Nat.mul_comm]
      exact Nat.mod_add_div _ _
    refine ⟨l+k,i+j,?_,?_⟩
    · rw [iterate_succ_apply',Nat.add_mul]
      change e.val.1 + n = _ at ht
      change (up A e).val.1 + _ = _
      omega
    intro z hz
    rw [iterate_succ_apply',he z hz,back_word,hj.eq _ (back_pos _ hz)]
    dsimp [e,k]
    push_cast
    ring

theorem at_return (d : Family c p M V G) (l : ℕ) (hn : n = d.val.1+l*p) :
    ((up A)^[n] d).val.1 = 0 ∧
    ∃ i : ℤ, ∀ z ∈ H₊, A.map d z - l*M =
      A.map ((up A)^[n] d) (back (word A d n) z) + i*vertical := by
  obtain ⟨k,i,ht,he⟩ := carries A d n
  let e := (up A)^[n] d
  have hh : e.val.1 + l*p = k*p := by
    change e.val.1 + n = _ at ht
    omega
  have ht' : e.val.1 = 0 := by
    simpa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e.property.1]
      using congrArg (· % p) hh
  rw [ht',zero_add] at hh
  have hkl := Nat.mul_right_cancel A.positive hh
  refine ⟨ht',i,fun z hz => ?_⟩
  rw [he z hz,hkl]
  ring

theorem at_origin (d : Family c p M V G) (l : ℕ) (hn : n = d.val.1+l*p)
    (hz : 0 < z.re) :
    Hits c p M V (A.map d z - l*M) 0 (point G (back (word A d n) z)) := by
  obtain ⟨ht,i,he⟩ := at_return A d l hn
  rw [he z hz,turns,← ht]
  exact (A.full _).sheet.hit _ (back_pos _ hz)

end LeanLibrary.SheetAddresses
