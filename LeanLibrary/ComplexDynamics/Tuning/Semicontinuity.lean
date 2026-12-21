module

public import LeanLibrary.ComplexDynamics.Tuning.Collar
public import LeanLibrary.ComplexDynamics.Tuning.Continuity

/-! Upper semicontinuity of the small filled sets selected by the marked four-ray return. -/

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

theorem radius_two (hc : c ∈ mandelbrotSet) (hz : z ∈ filled c) : ‖z‖ ≤ 2 := by
  obtain ⟨x,hx,he⟩ := (filled_compact c).exists_isMaxOn ⟨z,hz⟩ continuous_norm.continuousOn
  have hh : ‖quadraticMap c x‖ ≤ ‖x‖ := he (show quadraticMap c x ∈ filled c from
    (filled_iter_iff c x 1).mpr hx)
  have hl := norm_sub_le (quadraticMap c x) c
  rw [quadraticMap_def,add_sub_cancel_right,norm_pow] at hl
  rw [quadraticMap_def] at hh
  exact (show ‖z‖ ≤ ‖x‖ from he hz).trans (by nlinarith [norm_le_two_of_mem_mandelbrotSet hc])

theorem trapped_limit (M : Geometry c α β m x y U D V)
    {C Z : ℕ → ℂ} {A : ℕ → Set ℂ} {u v : ℕ → ℂ}
    (hc : Tendsto C atTop (𝓝 c)) (hz : Tendsto Z atTop (𝓝 z))
    (hM : ∀ i, MarkedReturn (C i) α β m (u i) (v i) (A i))
    (ha : ∀ i, Z i ∈ trapped (C i) (m+1) (A i)) :
    z ∈ staysIn ((quadraticMap c)^[m+1]) D := by
  have hm (i) := (hM i).gap.landing.parameter
  have ht (j : ℕ) : Tendsto (fun i => ((quadraticMap (C i))^[m+1])^[j] (Z i)) atTop
      (𝓝 (((quadraticMap c)^[m+1])^[j] z)) :=
    (joint_power (Y:=fun a => (quadraticMap a)^[m+1]) (joint_continuity _).1 j).continuousAt.tendsto.comp
      (hc.prodMk_nhds hz)
  refine (M.orbit_description z).mpr ⟨isBounded_iff_forall_norm_le.mpr ⟨2,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    refine le_of_tendsto (ht j).norm (.of_forall fun i => radius_two (hm i) ?_)
    rw [← iterate_mul]
    exact (filled_iter_iff _ _ _).mpr (ha i).1
  · exact fun j => piece_limit M.marked
      (tendsto_nhdsWithin_iff.mpr ⟨hc,.of_forall hm⟩) (ht j) hM (fun i => (ha i).2 j)

theorem trapped_upper (M : Geometry c α β m x y U D V)
    (ho : IsOpen K) (hi : staysIn ((quadraticMap c)^[m+1]) D ⊆ K) :
    ∀ᶠ a in 𝓝 c, ∀ {u v A}, MarkedReturn a α β m u v A → trapped a (m+1) A ⊆ K := by
  by_contra hn
  obtain ⟨C,hc,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  have he (i) : ∃ u v A, MarkedReturn (C i) α β m u v A ∧ ∃ z ∈ trapped (C i) (m+1) A, z ∉ K := by
    by_contra hh
    exact h i fun {u v A} hM z hz => by_contra fun h' => hh ⟨u,v,A,hM,z,hz,h'⟩
  choose u v A hM Z hZ hn using he
  obtain ⟨z,_,s,hs,hz⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq
    (x:=Z) fun i => mem_closedBall_zero_iff.mpr (radius_two (hM i).gap.landing.parameter (hZ i).1)
  have hm := trapped_limit M (hc.comp hs.tendsto_atTop) hz (u:=u ∘ s) (v:=v ∘ s) (A:=A ∘ s)
    (fun i => hM (s i)) (fun i => hZ (s i))
  exact ho.isClosed_compl.mem_of_tendsto hz (.of_forall fun i => hn (s i)) (hi hm)

theorem smooth_iterate (n : ℕ) :
    ContDiff ℝ 1 (uncurry (fun a => (quadraticMap a)^[n])) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    change ContDiff ℝ 1 (fun w : ℂ × ℂ => (quadraticMap w.1)^[n+1] w.2)
    simp only [iterate_succ_apply',quadraticMap_def]
    exact (ih.pow 2).add contDiff_fst

end LeanLibrary.Tuning
