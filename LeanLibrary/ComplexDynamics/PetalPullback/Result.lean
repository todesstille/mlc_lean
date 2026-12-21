module

public import LeanLibrary.ComplexDynamics.PetalPullback.Drift
public import LeanLibrary.ComplexDynamics.PetalPullback.Iterate
public import LeanLibrary.ComplexDynamics.PetalPullback.Map
public import LeanLibrary.ComplexDynamics.PetalPullback.Step
public import LeanLibrary.ComplexDynamics.PetalPullback.Disk
public import LeanLibrary.ComplexDynamics.PetalPullback.Distinct

public section
noncomputable section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

variable {c a u : ℂ} {ν n : ℕ} {A : Set ℂ}

theorem chart_through (C : Chart c a u ν n) (h : WholeRegion c A)
    (hn : c ∉ A) (ha : C.petal ⊆ A) (k : ℕ) :
    ThroughRegion C.R A (C.F^[k]) C.ι := by
  obtain ⟨hi,hp⟩ := chart_motion C k
  obtain ⟨hd,hb⟩ := chart_parameter C ha
  exact region_pullback h hn hp hi hd.continuousOn hb hd hb (n*k)
    (fun z hz => (chart_identity C k z hz).2)

theorem chart_disk_pair (C : Chart c a u ν n) {w : ℂ} (hw : w ∈ halfDomain C.R) (k : ℕ) :
    ball (C.F^[k] w) ((k:ℝ)/2) ⊆ halfDomain C.R ∧
      dist (C.F^[k] (C.F w)) (C.F^[k] w) < 2 := by
  refine ⟨half_disk hw (chart_identity C k w hw).1,?_⟩
  rw [← iterate_succ_apply,iterate_succ_apply']
  exact bounded_step C ((chart_motion C k).1 hw)

end LeanLibrary.PetalPullback
