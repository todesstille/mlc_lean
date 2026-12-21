module

public import LeanLibrary.ComplexDynamics.MovingBarrier.Nonzero
public import LeanLibrary.ComplexDynamics.MovingBarrier.Wall
public import LeanLibrary.ComplexDynamics.MovingBarrier.Fixed
public import LeanLibrary.ComplexDynamics.MovingBarrier.Time
public import LeanLibrary.ComplexDynamics.MovingBarrier.Slice

public section
noncomputable section

namespace LeanLibrary.MovingBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier

theorem moving_barrier {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ} {A : ℂ} {r : ℝ}
    (h : RepellingApproach n q c x P Z) (ha : A ≠ 0) (hr : 0 < r)
    (hd : DriftBox q A (movingMap n P Z) r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ScoreBarrier (movingMap n P Z t) (petalScore q A K t) := by
  obtain ⟨s,hs,hn⟩ := moving_nonzero h.toMovingReturn
  obtain ⟨K,δ,hk,hδ,hb⟩ := score_local h.order ha (lt_min hr hs)
  refine ⟨K,hk,?_⟩
  filter_upwards [time_window q (lt_min hr hs) hδ] with t ht
  obtain ⟨ht,ht',htδ,hm⟩ := ht
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht'
  refine ⟨slice_score _ _ _ _,?_,?_⟩
  · intro v he
    have hv : v ≠ 0 := by
      rintro rfl
      exact (score_center h.order A K ht).ne' he
    obtain ⟨hv1,hv2⟩ := lt_min_iff.mp (hb t htδ v he.ge)
    exact image_of_wall h.order ha hk ht hm hv (hn t ht.le ht2 v hv2 hv) he
      (hd t ht.le ht1 v hv1 hv)
  · intro v he hv
    by_contra hn'
    have hD := hd t ht.le ht1 v (lt_min_iff.mp (hb t htδ v hv)).1 hn'
    rw [he] at hD
    exact (only_center h.order ha hk ht hm hn' hD).not_ge hv

end LeanLibrary.MovingBarrier
