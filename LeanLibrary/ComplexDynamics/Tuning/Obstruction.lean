module

public import LeanLibrary.ComplexDynamics.Tuning.ParameterContinuity

/-! A nonconstant deformation and positive area are necessary for any remaining nonroot discontinuity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

/-- A nontrivial deformation is supported on positive area. -/
theorem nonzero_deformation {A : ℂ → ℂ ≃ₜ ℂ} (h : Deformation d μ A)
    (hμ : Data μ k R) (hne : moved d A 1 ≠ d) : 0 < volume (support μ) := by
  by_contra! hz
  have hh : ∀ᵐ z ∂volume, μ z = 0 := ae_iff.mpr (nonpos_iff_eq_zero.mp hz)
  obtain ⟨_,⟨p,u,v,hp,hs⟩,_⟩ := h.data 1 (by simp)
  rw [one_smul] at hs
  have hv : v =ᵐ[volume] 0 := by
    filter_upwards [hh,hs.equation] with z hz he
    simp [he,hz]
  have he : (A 1 : ℂ → ℂ) = id := by
    apply ((A 1).continuous.ae_eq_iff_eq volume continuous_id).mp
    have hh' := (hs.representation hp hμ).1
    rwa [cauchyTransform_congr_ae hv,cauchyTransform_zero,add_zero] at hh'
  exact hne (by simp [moved,center_apply,he])

/-- An obstruction at the target, with an explicit analytic disk of
global conjugacies. No assertion that such a disk exists is made. -/
def MovingTarget (d : ℂ) : Prop :=
  d ∈ interior mandelbrotSet ∧ (∀ n, d ∉ locus n) ∧
  ∃ (μ : ℂ → ℂ) (k : ℝ≥0) (R : ℝ) (A : ℂ → ℂ ≃ₜ ℂ),
    k < 1 ∧ Data μ k R ∧ Preserved d μ ∧ support μ ⊆ filled d ∧
    0 < volume (support μ) ∧ Deformation d μ A ∧ moved d A 1 ≠ d

theorem NormalCharts.obstruction {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (h : NormalCharts Y K χ c) (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Realizes (Y c) K (χ c) H) (hn : ¬ ContinuousAt χ c) :
    MovingTarget (χ c) ∧ 0 < volume K := by
  have hd : (χ c : ℂ) ∈ interior mandelbrotSet := by
    by_contra hu
    exact hn (h.continuous hf hH (.inl ⟨subset_closure (χ c).property,hu⟩))
  have hl (n) : (χ c : ℂ) ∉ locus n := fun hl =>
    hn (h.continuous hf hH (.inr ⟨n,hl⟩))
  obtain ⟨U,hu,ha⟩ := not_tendsto_iff_exists_frequently_notMem.mp
    (show ¬ Tendsto χ (𝓝 c) (𝓝 (χ c)) from hn)
  obtain ⟨A,ht,he⟩ := exists_seq_forall_of_frequently ha
  obtain ⟨s,L,G,hs,hg⟩ := h A ht
  obtain ⟨t,ht',hG⟩ := hg.chart hf (tendsto_subtype_rng.mp (ht.comp hs.tendsto_atTop))
    (χ c).property hH.topological
  have hne : t ≠ (χ c : ℂ) := by
    intro ht
    rw [ht] at ht'
    have hlim : Tendsto (fun j => χ (A (s j))) atTop (𝓝 (χ c)) :=
      tendsto_subtype_rng.mpr ht'
    obtain ⟨j,hj⟩ := (hlim.eventually hu).exists
    exact he (s j) hj
  have hj := transition_plane hH.plane hg.plane
  have hc := transition_conjugacy hH.topological hG
  obtain ⟨B,hB,h1,_⟩ := conjugacy_disk hj (χ c).property hc
  obtain ⟨k,hk,R,hμ,_⟩ := coefficient_data hj (filled_compact (χ c))
  have hm := nonzero_deformation hB hμ (h1.trans_ne hne)
  refine ⟨⟨hd,hl,_,k,R,B,hk,hμ,conjugacy_preserves hj hc,support_indicator_subset,
    hm,hB,h1.trans_ne hne⟩,?_⟩
  have hp := hm.trans_le (measure_mono support_indicator_subset)
  rw [← hH.topological.filled_image] at hp
  exact pos_iff_ne_zero.mpr (mt (maps_null hH.plane) hp.ne')

theorem parameter_obstruction (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w) (hf : ¬ ContinuousAt (parameter hw) c) :
    MovingTarget (parameter hw c) ∧ 0 < volume (filled c) ∧
      ∀ {x y U D V}, Geometry c α β m x y U D V → 0 < volume (trapped c (m+1) U) := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := (parameter_spec hw c).resolve_left fun h => hn h.1
  rw [← M.thick.exactSet] at hH
  obtain ⟨ho,hp⟩ := (parameter_normal hw c hn M).obstruction (joint_continuity _).1 hH hf
  rw [M.thick.exactSet] at hp
  refine ⟨ho,hp.trans_le (measure_mono fun z hz => hz.1),?_⟩
  intro x y U D V G
  rwa [(G.unique_piece M.marked).2.2]

theorem parameter_continuous_of_null (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w) (hz : volume (filled c) = 0 ∨ volume (filled (parameter hw c)) = 0) :
    ContinuousAt (parameter hw) c := by
  by_contra hf
  obtain ⟨⟨_,_,μ,_,_,_,_,_,_,hi,hp,_⟩,hc,_⟩ := parameter_obstruction hw c hn hf
  exact hz.elim hc.ne' (hp.trans_le (measure_mono hi)).ne'

end LeanLibrary.Tuning
