module

public import LeanLibrary.ComplexDynamics.BinarySheetShift.Normalize

/-! BinarySheetShift — Forward. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BinarySheetShift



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

/-- e describes the earlier hit and d the hit one step later.
Only the vertical translation is a free integer. -/
structure Link (A : Atlas c p M V G) (e : Family c p M V G) (b : Bool)
    (d : Family c p M V G) (i : ℤ) : Prop where
  time : d.val.1 = (e.val.1+1)%p
  eq : ∀ z ∈ H₊, A.map d z = A.map e (halve b z) + ((e.val.1+1)/p:ℕ)*M + i*vertical

variable (A : Atlas c p M V G)

def next (e : Family c p M V G) (b : Bool) (i : ℤ) (z : ℂ) :=
  A.map e (halve b z) + ((e.val.1+1)/p:ℕ)*M + i*vertical

theorem advance (e : Family c p M V G) (b : Bool) (i : ℤ) :
    Sheet c p M V H₊ (point G) ((e.val.1+1)%p) (next A e b i) := by
  constructor
  · intro z hz
    have hh : AnalyticAt ℂ (halve b) z :=
      (analyticAt_id.add analyticAt_const).div analyticAt_const (by norm_num)
    exact ((((A.full e).sheet.analytic _ (halve_pos hz b)).comp hh).add
      analyticAt_const).add analyticAt_const
  intro z hz
  have hh := hits_forward ((A.full e).sheet.hit _ (halve_pos hz b)) 1
  rw [iterate_one,half_forward A.chart hz b] at hh
  exact (turns i).mpr (reduce hh)

theorem link (e : Family c p M V G) (b : Bool) :
    ∃ d i, Link A e b d i := by
  have hx := in_slit in_polygon
  have hh := (advance A e b 0).hit _ hx.1
  obtain ⟨d,i,ht,he⟩ := A.normalize hx (Nat.mod_lt _ A.positive) hh
  have hu := advance A e b i
  rw [← ht] at hu
  have hw : next A e b i anchor = A.map d anchor := by
    rw [he];simp [next]
  exact ⟨d,i,ht,fun z hz => (A.extend hx hu hw hz).symm⟩

theorem Link.right {A : Atlas c p M V G} {j : ℤ}
    (h : Link A e b d i) (h' : Link A e b f j) :
    d = f ∧ i = j := by
  have hx := in_slit in_polygon
  have he : A.map d anchor + ((j-i:ℤ):ℂ)*vertical = A.map f anchor := by
    rw [h.eq _ hx.1,h'.eq _ hx.1,Int.cast_sub]
    ring
  obtain ⟨hd,hij⟩ := A.same hx (h.time.trans h'.time.symm) he
  exact ⟨hd,(sub_eq_zero.mp hij).symm⟩

end LeanLibrary.BinarySheetShift
