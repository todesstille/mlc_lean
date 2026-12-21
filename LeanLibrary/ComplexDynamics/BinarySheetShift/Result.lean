module

public import LeanLibrary.ComplexDynamics.BinarySheetShift.Inverse

/-! BinarySheetShift — Result. -/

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

variable (A : Atlas c p M V G)

def step (r : Family c p M V G × Bool) := (link A r.1 r.2).choose

theorem step_link (e : Family c p M V G) (b : Bool) :
    ∃ i, Link A e b (step A (e,b)) i := (link A e b).choose_spec

theorem bijective : Bijective (step A) := by
  constructor
  · rintro ⟨e,b⟩ ⟨f,b'⟩ he
    obtain ⟨i,hi⟩ := step_link A e b
    obtain ⟨j,hj⟩ := step_link A f b'
    rw [he] at hi
    obtain ⟨rfl,rfl,_⟩ := hi.left hj
    rfl
  · intro d
    obtain ⟨e,b,i,h⟩ := prev_exists A d
    obtain ⟨j,hj⟩ := step_link A e b
    exact ⟨(e,b),(hj.right h).1⟩

def reorder : Family c p M V G × Bool ≃ Family c p M V G :=
  Equiv.ofBijective (step A) (bijective A)

def up (d : Family c p M V G) := ((reorder A).symm d).1

def bit (d : Family c p M V G) := ((reorder A).symm d).2

theorem up_bit (d : Family c p M V G) : reorder A (up A d,bit A d) = d :=
  (reorder A).apply_symm_apply d

theorem up_step (e : Family c p M V G) (b : Bool) :
    up A (reorder A (e,b)) = e ∧ bit A (reorder A (e,b)) = b := by
  simp [up,bit]

theorem prev_link (d : Family c p M V G) : ∃ i, Link A (up A d) (bit A d) d i := by
  have hh : ∃ i, Link A (up A d) (bit A d) (reorder A (up A d,bit A d)) i :=
    step_link A _ _
  rwa [up_bit] at hh

end LeanLibrary.BinarySheetShift
