module

public import LeanLibrary.ComplexDynamics.BinarySheetShift.Map

/-! BinarySheetShift — Normalize. -/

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
include A

theorem Atlas.normalize (hx : x ∈ slit) (ht : m < p)
    (hz : Hits c p M V z m (point G x)) :
    ∃ (d : Family c p M V G) (l : ℤ), d.val.1 = m ∧ A.map d x = z+l*vertical := by
  obtain ⟨B,hB,he⟩ := StabilizedBranches.extend (ExteriorSheets.target A.chart A.critical) hx
    A.linear rfl (no_cycle A.chart A.base m) hz
  let l := ⌊(B anchor).im / (2*Real.pi)⌋
  let D := fun v => B v+((-l:ℤ):ℂ)*vertical
  have hd : (D anchor).im ∈ Ico 0 (2*Real.pi) := by
    simpa [D,vertical,sub_eq_add_neg] using (floor_strip (a := (B anchor).im)
      (by positivity : 0 < 2*Real.pi) l).mpr rfl
  let d : Family c p M V G := ⟨(m,D anchor),ht,hd,D,translated hB (-l),rfl⟩
  have hi : Sheet c p M V slit (point G) m (branch d) := sheet d
  have hs := common (ExteriorSheets.target A.chart A.critical) A.linear rfl hi
    (translated hB (-l)) (in_slit in_polygon) (based d)
  refine ⟨d,-l,rfl,?_⟩
  rw [(A.full d).eq hx,hs hx,← he]

theorem Atlas.same (hx : x ∈ slit) (ht : d.val.1 = e.val.1)
    (he : A.map d x + i*vertical = A.map e x) : d = e ∧ i = 0 := by
  have h₁ := translated (sheet d) i
  rw [ht] at h₁
  rw [(A.full d).eq hx,(A.full e).eq hx] at he
  have hw : branch d anchor+i*vertical = branch e anchor :=
    common (ExteriorSheets.target A.chart A.critical) A.linear rfl h₁ (sheet e) hx he
      (in_slit in_polygon)
  rw [based,based] at hw
  have hi : i = 0 := unique_turn d.property.2.1 e.property.2.1
    (by simpa [vertical] using congrArg Complex.im hw)
  subst i
  simp only [Int.cast_zero,zero_mul,add_zero] at hw
  exact ⟨Subtype.ext (Prod.ext ht hw),rfl⟩

omit A in
theorem whole (hb : Sheet c p M V H₊ (point G) m B) :
    Sheet c p M V slit (point G) m B :=
  ⟨hb.analytic.mono (fun _ hz => hz.1),fun _ hz => hb.hit _ hz.1⟩

theorem Atlas.extend (hx : x ∈ slit) (hd : Sheet c p M V H₊ (point G) d.val.1 B)
    (he : B x = A.map d x) : EqOn B (A.map d) H₊ := by
  have hg := ExteriorSheets.target A.chart A.critical
  have hh := common hg A.linear rfl (whole hd) (whole (A.full d).sheet) hx he
  exact hd.analytic.eqOn_of_preconnected_of_eventuallyEq (A.full d).sheet.analytic
    (convex_halfSpace_re_gt 0).isPreconnected (z₀:=x) hx.1
    (hh.eventuallyEq_of_mem (hg.domain.mem_nhds hx))

end LeanLibrary.BinarySheetShift
