module

public import LeanLibrary.ComplexDynamics.BackwardHeight.Minimum
public import LeanLibrary.ComplexDynamics.BackwardHeight.Scale
public import LeanLibrary.ComplexDynamics.BackwardHeight.Step
public import LeanLibrary.ComplexDynamics.BackwardHeight.Uniform
public import LeanLibrary.ComplexDynamics.BackwardHeight.Coordinate
public import LeanLibrary.ComplexDynamics.BackwardHeight.Choose

public section
noncomputable section

namespace LeanLibrary.BackwardHeight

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
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier

theorem height_segment {w : ℝ → ℝ} {D s : ℝ} (hc : ContinuousOn w (Ioi 0))
    (hd : 1 < D) (hs : 0 < s) (h : ∀ t : ℝ, 0 < t → t ≤ s → w (D*t)+1/2 ≤ w t)
    (K : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc b (D*b), K < w t := by
  obtain ⟨B,hB⟩ := height_minimum (D := D) hc hs
  have hi : ∀ n : ℕ, ∀ t ∈ Icc (s/D^n) (D*(s/D^n)), B+(n:ℝ)/2 ≤ w t := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih => exact fun _ ht => height_step h (rescale_interval hs hd ht) ih
  obtain ⟨n,hn⟩ := enough_steps K B
  have hD : 0 < D := by linarith
  exact ⟨s/D^n,by positivity,fun t ht => hn.trans_le (hi n t ht)⟩

theorem positive_segment {D : ℝ} {a : ℝ → ℂ} {F : ℂ → ℂ → ℂ} {q : ℕ} {A : ℂ} {r : ℝ}
    (hq : 0 < q) (ha : A ≠ 0) (hr : 0 < r) (hd : DriftBox q A F r) (hD : 1 < D)
    (he : follows (F 0) a D) (hc : ContinuousOn a (Ioi 0)) (hn : ∀ t : ℝ, 0 < t → a t ≠ 0)
    (hl : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (K : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ t ∈ Icc s (D*s), 0 < petalScore q A K 0 (a t) := by
  obtain ⟨s,hs,hb⟩ := height_gain hq hr hd he hn hl
  obtain ⟨b,hb',ht⟩ := height_segment (height_continuous ha q hc hn) hD hs hb K
  exact ⟨b,hb',fun t h => score_of_real ha (hn t (hb'.trans_le h.1)) (ht t h)⟩

end LeanLibrary.BackwardHeight
