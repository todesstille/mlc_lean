module

public import LeanLibrary.ComplexDynamics.PhysicalSheetOrbit.Result

/-! Normalized exterior panels and exclusion of all earlier visits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalRayPanels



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

/-- Closed sides, excluding height zero. -/
def panel : Set ℂ := {z | 0 < z.re ∧ z.re ≤ 1 ∧ z.im ∈ Icc (0:ℝ) 1}

def width := R.b-R.a

def ratio := shoulderLevel (R.m+1)

def argAt (z : ℂ) := R.a+width R*z.im

def htAt (z : ℂ) := width R*z.re

def panelMap (d : 𝓕) (z : ℂ) := entry R d (argAt R z) (htAt R z)

def targetAt (z : ℂ) := external c R.a (width R) z

theorem included {η : ℝ} : SideRectangles.strip η ⊆ panel :=
  fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2.1.le,hz.2.2.2.1.le⟩

theorem width_pos : 0 < width R := sub_pos.mpr R.data.frame.lower

theorem low : 0 < ratio R := R.data.frame.pos

theorem small : ratio R < 1/2 := R.data.frame.small

theorem args (hz : z ∈ panel) : argAt R z ∈ Icc R.a R.b ∧ htAt R z ∈ Ioc 0 (width R) := by
  have hw := width_pos R
  have hi := mul_le_of_le_one_right hw.le hz.2.2.2
  have h₀ := mul_nonneg hw.le hz.2.2.1
  unfold argAt htAt
  exact ⟨⟨by linarith,by unfold width at *;linarith⟩,mul_pos hw hz.1,
    mul_le_of_le_one_right hw.le hz.2.1⟩

theorem target_eq (z : ℂ) :
    targetAt R z = PhysicalRayClocks.ray c (argAt R z) (htAt R z) := by
  unfold targetAt external PhysicalRayClocks.ray comp
  congr 1
  apply Complex.ext <;> simp [ExteriorPiece.normalize,argAt,htAt,add_comm]

theorem identify {s' t' : ℝ} (hs : s ∈ Icc R.a R.b) (ht : 0 < t)
    (hs' : s' ∈ Icc R.a R.b) (ht' : 0 < t')
    (he : PhysicalRayClocks.ray c s t = PhysicalRayClocks.ray c s' t') :
    s = s' ∧ t = t' := by
  rw [PhysicalRayClocks.ray_eq,PhysicalRayClocks.ray_eq] at he
  obtain ⟨ha,hb⟩ := ray_coordinates_inj (chosen_chart R.data.source) (direction_norm _)
    (direction_norm _) (by positivity) (by positivity) he
  exact ⟨gap_injective R.data.frame.upper hs hs' ha,mul_left_cancel₀ (by positivity) hb⟩

theorem target_inj : InjOn (targetAt R) panel := by
  intro z hz w hw he
  rw [target_eq,target_eq] at he
  obtain ⟨ha,hb⟩ := identify R (args R hz).1 (args R hz).2.1 (args R hw).1 (args R hw).2.1 he
  exact Complex.ext (mul_left_cancel₀ (width_pos R).ne' hb)
    (mul_left_cancel₀ (width_pos R).ne' (add_left_cancel ha))

end LeanLibrary.PhysicalRayPanels
