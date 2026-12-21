module

public import LeanLibrary.ComplexDynamics.PanelSeparation.Agreement

/-! PanelSeparation — Shift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSeparation



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D W : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

open LeanLibrary.ClosedWindowDigits

open LeanLibrary.RescaledWindows LeanLibrary.BinarySheetShift LeanLibrary.SheetAddresses
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodExtension LeanLibrary.HalfPlaneSheets
variable {p : ℕ} {M : ℂ} {V : ℂ → ℂ}
local notation "𝓐" => Atlas e p M V (seriesAt e)
local notation "𝓕" => Family e p M V (seriesAt e)

open LeanLibrary.SheetProfiles

open LeanLibrary.PhysicalInversion LeanLibrary.KoenigsGerms LeanLibrary.StabilizedBranches
open LeanLibrary.LiftDifferentials LeanLibrary.ExteriorPiece

open LeanLibrary.PhysicalSheetOrbit
variable (R : TraceData c e p M V)

open LeanLibrary.PhysicalRayPanels
open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon
variable {d f : Family e p M V (seriesAt e)} {l j : ℕ} {i : ℤ}

theorem compare_clocks (he : level d n = level f l) (hp : 0 < p) :
    d.val.1 = f.val.1 ∧ n = l := by
  unfold level at he
  have hh := congrArg (· % p) he
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt d.property.1,Nat.mod_eq_of_lt f.property.1] at hh
  rw [hh] at he
  exact ⟨hh,Nat.mul_right_cancel hp (Nat.add_left_cancel he)⟩

theorem shift_eval {P : ℂ} {v : ℂ → ℂ} {k : ℤ × ℤ} (he : z + shift P k = w)
    (h : (l:ℤ)-(n:ℤ) = k.1) :
    representative P v n z = representative P v l w := by
  have hh : w - l*P = z - n*P + k.2*PeriodExtension.vertical := by
    rw [← he,shift,← h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    ring
  rw [representative,representative,hh,exp_add,PeriodExtension.vertical,
    exp_int_mul_two_pi_mul_I,mul_one]

theorem recover_shift {k : ℤ × ℤ} (hz : z ∈ SideRectangles.strip (ratio R))
    (hw : w ∈ SideRectangles.strip (ratio R))
    (he : panelMap R d z + shift R.P k = panelMap R f w) :
    d.val.1 = f.val.1 ∧ z = w ∧ k.1 = 0 ∧
      model R d (argAt R z) (htAt R z) = model R f (argAt R z) (htAt R z) := by
  obtain ⟨ha,hb⟩ := args R (included hz)
  obtain ⟨ha',hb'⟩ := args R (included hw)
  have hi := follow R d ha hb.1
  have hj := follow R f ha' hb'.1
  have hu := (level_large d R.A.positive).eventually
    (SheetProfiles.fixed R.A R.data R.log R.base hb.1)
  obtain ⟨j,⟨hd,hv⟩,hf⟩ := (((tendsto_add_atTop_nat (-k.1).toNat).eventually (hi.and hu)).and
    ((tendsto_add_atTop_nat k.1.toNat).eventually hj)).exists
  let i := j + (-k.1).toNat
  let l := j + k.1.toNat
  have hk : (l:ℤ)-(i:ℤ) = k.1 := by unfold l i;omega
  have ht := shift_eval (v:=R.v) he hk
  unfold panelMap at ht
  rw [hd,hf] at ht
  obtain ⟨hn,rfl,hm⟩ := recover R hz hw ht
  obtain ⟨hr,hr'⟩ := compare_clocks hn R.A.positive
  refine ⟨hr,rfl,by omega,?_⟩
  unfold model
  rw [hv d _ ha _ ⟨hb.1,le_rfl⟩,hv f _ ha _ ⟨hb.1,le_rfl⟩,hm]

end LeanLibrary.PanelSeparation
