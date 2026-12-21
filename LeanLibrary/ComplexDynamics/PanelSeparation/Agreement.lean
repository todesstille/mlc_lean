module

public import LeanLibrary.ComplexDynamics.PhysicalRayPanels.Result

/-! Non-overlap of physical panels on the actual torus. -/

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

theorem local_target (A : Atlas e p M V (seriesAt e)) (hz : 0 < z.re) :
    ∃ U ∈ 𝓝 z, U ⊆ half ∧ IsPreconnected U ∧
      RegularPullbacks.Target e U (point (seriesAt e)) := by
  let U := half ∩ ({w : ℂ | z.im-1/4 < w.im} ∩ {w : ℂ | w.im < z.im+1/4})
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hc : Convex ℝ U := (convex_halfSpace_re_gt 0).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hu : z ∈ U := ⟨hz,sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩
  have hw : ∀ x ∈ U, ∀ y ∈ U, |x.im-y.im| < (2:ℝ)^0 := by
    intro x hx y hy
    simp only [U,mem_inter_iff,mem_ofPred_eq] at hx hy
    rw [pow_zero,abs_lt]
    constructor <;> linarith [hx.2.1,hx.2.2,hy.2.1,hy.2.2]
  refine ⟨U,ho.mem_nhds hu,inter_subset_left,hc.isPreconnected,?_⟩
  have ht := DelayedRayTargets.target A.chart A.critical ho hc ⟨z,hu⟩ inter_subset_left hw 0
  have he : point (seriesAt e) ∘ DelayedRayTargets.retreat 0 0 = point (seriesAt e) := by
    ext x; simp [DelayedRayTargets.retreat]
  rwa [he] at ht

theorem same (A : Atlas e p M V (seriesAt e)) (hz : 0 < z.re) (ht : d.val.1 = f.val.1)
    (he : A.map d z + i*PeriodExtension.vertical = A.map f z) :
    d = f ∧ i = 0 := by
  obtain ⟨U,hu,hp,hk,hg⟩ := local_target A hz
  let B := fun w => A.map d w + i*PeriodExtension.vertical
  have hb : Sheet e p M V half (point (seriesAt e)) f.val.1 B := by
    rw [← ht]
    exact ⟨fun w hw => ((A.full d).sheet.analytic _ hw).add analyticAt_const,
      fun w hw => (turns i).mpr ((A.full d).sheet.hit _ hw)⟩
  have hf := (A.full f).sheet
  have hh : EqOn B (A.map f) U := agree hg (Subset.refl _) hk A.linear rfl
    (hb.analytic.continuousOn.mono hp) (hf.analytic.continuousOn.mono hp)
    (fun w hw => hb.hit w (hp hw)) (fun w hw => hf.hit w (hp hw)) (mem_of_mem_nhds hu) he
  have hd : EqOn B (A.map f) half := hb.analytic.eqOn_of_preconnected_of_eventuallyEq
    hf.analytic (convex_halfSpace_re_gt 0).isPreconnected (z₀:=z) hz (hh.eventuallyEq_of_mem hu)
  exact A.same (in_slit in_polygon) ht (i:=i) (hd (in_slit in_polygon).1)

end LeanLibrary.PanelSeparation
