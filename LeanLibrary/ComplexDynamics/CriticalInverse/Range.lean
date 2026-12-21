module

public import LeanLibrary.ComplexDynamics.CriticalInverse.Sheet

/-! The principal cubic sheet covers the slit plane and reaches the critical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalInverse

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem ramified_analytic (z : ℂ) : AnalyticAt ℂ ramified z := by
  unfold ramified
  exact (analyticAt_id.pow 2).mul (analyticAt_const.add analyticAt_id)

theorem ramified_regular (hz : z ∈ sheet) : deriv ramified z ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ramified_analytic z)).mp
    ⟨_,sheet_open.mem_nhds hz,sheet_injective⟩

theorem image_open : IsOpen (ramified '' sheet) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact regular_image (sheet_open.mem_nhds hz) (ramified_analytic _) (ramified_regular hz)

theorem sheet_boundary (hz : z ∈ closure sheet) (hs : ramified z ∈ slitPlane) :
    z ∈ sheet := by
  have ha : 0 ≤ z.re :=
    closure_minimal (fun _ (hw : _ ∈ sheet) => (show _ from hw.1.le))
      (isClosed_le (continuous_const (y := (0:ℝ))) continuous_re) hz
  have hb : z.im^2 ≤ 2*z.re+3*z.re^2 :=
    closure_minimal (fun _ (hw : _ ∈ sheet) => (show _ from hw.2.le))
      (isClosed_le (show Continuous (fun z : ℂ => z.im^2) by fun_prop)
        (show Continuous (fun z : ℂ => 2*z.re+3*z.re^2) by fun_prop)) hz
  have hc : z.im^2 < 2*z.re+3*z.re^2 := by
    refine lt_of_le_of_ne hb fun he => ?_
    rw [mem_slitPlane_iff,(parts z).2,he,sub_self,mul_zero] at hs
    have hu := hs.resolve_right (not_not.mpr rfl)
    rw [(parts z).1,he] at hu
    linarith [sq_nonneg z.re,pow_nonneg ha 3]
  exact ⟨lt_of_le_of_ne ha (by intro he;rw [← he] at hc;nlinarith),hc⟩

theorem sheet_norm (hz : z ∈ sheet) : ‖z‖^2 ≤ ‖ramified z‖ := by
  have hn := re_le_norm (1+z)
  rw [add_re,one_re] at hn
  rw [ramified,norm_mul,norm_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [hz.1])

theorem image_closed : closure (ramified '' sheet) ∩ slitPlane ⊆ ramified '' sheet := by
  rintro y ⟨hc,hs⟩
  let K := closedBall (0:ℂ) (‖y‖+2) ∩ closure sheet
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closure
  have hu : y ∈ closure (ramified '' K) := by
    rw [mem_closure_iff_frequently] at hc ⊢
    apply (hc.and_eventually (show ∀ᶠ z in 𝓝 y, z ∈ ball y 1 from ball_mem_nhds y one_pos)).mono
    rintro _ ⟨⟨z,hz,rfl⟩,h⟩
    refine ⟨z,⟨mem_closedBall_zero_iff.mpr ?_,subset_closure hz⟩,rfl⟩
    rw [mem_ball,dist_eq_norm] at h
    nlinarith [sheet_norm hz,norm_le_norm_sub_add (ramified z) y]
  rw [(hK.image (show Continuous ramified by unfold ramified;fun_prop)).isClosed.closure_eq] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact ⟨z,sheet_boundary hz.2 hs,rfl⟩

theorem sheet_cover : slitPlane ⊆ ramified '' sheet := by
  have hs : (1:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hz : (1:ℂ) ∈ sheet := by norm_num [sheet]
  exact (starConvex_one_slitPlane.isPathConnected hs).isConnected.isPreconnected.subset_of_closure_inter_subset
    image_open ⟨_,sheet_slit hz,1,hz,rfl⟩ image_closed

def root (y : ℂ) : ℂ := if y = 0 then 0 else invFunOn ramified sheet y

@[simp] theorem root_zero : root 0 = 0 := ite_eq_left rfl

theorem root_solves (hy : y ∈ slitPlane) :
    root y ∈ sheet ∧ ramified (root y) = y := by
  have hn : y ≠ 0 := by intro he; simp [he,mem_slitPlane_iff] at hy
  rw [root,ite_eq_right hn]
  exact invFunOn_pos (sheet_cover hy)

theorem root_left (hz : z ∈ sheet) : root (ramified z) = z := by
  obtain ⟨hm,he⟩ := root_solves (sheet_slit hz)
  exact sheet_injective hm hz he

theorem root_analytic : AnalyticOnNhd ℂ root slitPlane := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := sheet_cover hy
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 z] root ∘ ramified :=
    (show ∀ᶠ u in 𝓝 z, u ∈ sheet from sheet_open.mem_nhds hz).mono
      fun _ hu => (root_left hu).symm
  exact (analyticAt_comp_iff_of_deriv_ne_zero (ramified_analytic _) (ramified_regular hz)).mp
    (analyticAt_id.congr he)

theorem root_small (hy : y ∈ slitPlane) : ‖root y‖^2 ≤ ‖y‖ := by
  obtain ⟨hm,he⟩ := root_solves hy
  exact (sheet_norm hm).trans_eq (congrArg norm he)

end LeanLibrary.CriticalInverse
