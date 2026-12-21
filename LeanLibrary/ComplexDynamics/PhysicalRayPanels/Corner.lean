module

public import LeanLibrary.ComplexDynamics.PhysicalRayPanels.Panel

/-! PhysicalRayPanels — Corner. -/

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

theorem panel_cont (d : 𝓕) : ContinuousOn (panelMap R d) panel := by
  have hh : Continuous (fun z => (argAt R z,htAt R z)) := by
    unfold argAt htAt
    fun_prop
  exact (entry_cont R d (width_pos R)).comp (s:=panel) (f:=fun z => (argAt R z,htAt R z))
    hh.continuousOn (fun _ hz => args R hz)

theorem panel_hits (d : 𝓕) (hz : z ∈ panel) :
    Hits c ((R.m+1)*p) R.P R.v (panelMap R d z) ((R.m+1)*d.val.1) (targetAt R z) := by
  rw [target_eq]
  exact hits R d (args R hz).1 (args R hz).2.1

theorem panel_inj (d : 𝓕) : InjOn (panelMap R d) panel := by
  intro z hz w hw he
  have hh := panel_hits R d hz
  rw [he] at hh
  obtain ⟨_,h₁,h₂⟩ := (hh.and (panel_hits R d hw)).exists
  exact target_inj R hz hw (h₁.symm.trans h₂)

theorem angle_mem (d : 𝓕) (n : ℕ) (hs : s ∈ Icc R.a R.b) :
    angle R d n s ∈ Icc R.a R.b := word_maps R.data.wake _ hs

theorem height_positive (n : ℕ) (ht : 0 < t) :
    0 < PhysicalSheetOrbit.height R n t := mul_pos (pow_pos (low R) n) ht

/-- An earlier return fits into a closed corner cut from the
physical panel. In particular no point of the open panel occurs. -/
theorem corner (d : 𝓕) (n : ℕ) (hs : s ∈ Icc R.a R.b) (ht : t ≤ width R) :
    PhysicalSheetOrbit.height R (n+1) t ≤ width R * ratio R ∧
    (angle R d (n+1) s ≤ R.a + width R * ratio R ∨
      R.b - width R * ratio R ≤ angle R d (n+1) s) := by
  constructor
  · have hh := pow_le_one₀ (low R).le (show ratio R ≤ 1 by linarith [small R]) (n:=n)
    change ratio R ^ (n+1)*t ≤ _
    rw [pow_succ]
    have hu := mul_le_of_le_one_left (low R).le hh
    exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (pow_nonneg (low R).le _) (low R).le)).trans
      ((mul_le_mul_of_nonneg_right hu (width_pos R).le).trans_eq (mul_comm ..))
  have hu := angle_mem R d n hs
  have hh := low R
  rw [angle_next]
  cases bit R.A ((BinarySheetShift.up R.A)^[n] d)
  · left
    simp [pullAngle,div_eq_mul_inv]
    unfold width
    unfold ratio shoulderLevel at *
    nlinarith [hu.2]
  · right
    simp [pullAngle,div_eq_mul_inv]
    unfold width
    unfold ratio shoulderLevel at *
    nlinarith [hu.1]

theorem exclusion (d : 𝓕) (hz : z ∈ panel) (hw : w ∈ SideRectangles.strip (ratio R))
    (n : ℕ) : prior R d (n+1) (argAt R z) (htAt R z) ≠ targetAt R w := by
  intro he
  have ha := args R hz
  have hb := args R (included hw)
  rw [target_eq] at he
  obtain ⟨hs,ht⟩ := identify R (angle_mem R d _ ha.1) (height_positive R _ ha.2.1)
    hb.1 hb.2.1 he
  obtain ⟨hu,hv⟩ := corner R d n ha.1 ha.2.2
  rw [hs] at hv
  rw [ht] at hu
  rcases hw.2.2.2.2 with hh|⟨hh,hj⟩
  · exact (mul_lt_mul_of_pos_left hh (width_pos R)).not_ge hu
  unfold argAt at hv
  rcases hv with hv|hv
  · linarith [mul_lt_mul_of_pos_left hh (width_pos R)]
  have he' := mul_lt_mul_of_pos_left hj (width_pos R)
  unfold width at *
  linarith

end LeanLibrary.PhysicalRayPanels
