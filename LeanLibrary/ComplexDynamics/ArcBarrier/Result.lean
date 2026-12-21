module

public import LeanLibrary.ComplexDynamics.ArcBarrier.Cross
public import LeanLibrary.ComplexDynamics.ArcBarrier.Scale
public import LeanLibrary.ComplexDynamics.ArcBarrier.Exit
public import LeanLibrary.ComplexDynamics.ArcBarrier.Limit
public import LeanLibrary.ComplexDynamics.ArcBarrier.Shift

public section
noncomputable section

namespace LeanLibrary.ArcBarrier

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

variable {F : ℂ → ℂ} {H : ℂ → ℝ} {γ : ℝ → ℂ} {s D t : ℝ} {v : ℂ}

theorem arc_positive (hc : ContinuousOn γ (Ioi 0)) (hf : ScoreBarrier F H)
    (he : follows F γ D) (hd : 1 < D) (hs : 0 < s) (hi : ∀ a ∈ Icc s (D*s), 0 < H (γ a))
    {n : ℕ} (ht : 0 < t) (hu : t ≤ D*s) (hn : s ≤ D^n*t) : 0 < H (γ t) := by
  induction n generalizing t with
  | zero => exact hi t ⟨by simpa using hn,hu⟩
  | succ n ih =>
    by_cases hst : s ≤ t
    · exact hi t ⟨hst,hu⟩
    by_contra! hno
    obtain ⟨b,hb,hb'⟩ := score_crossing hc hf.continuous ht (le_of_not_ge hst) hno
      (score_start hd hs hi)
    obtain ⟨hb0,hp,hq,hl⟩ := scale_crossing hd ht hb hn
    exact barrier_exit hf he hb0 hb' (ih hp hq hl)

theorem barrier_endpoint (hc : ContinuousOn γ (Ioi 0)) (hf : ScoreBarrier F H)
    (he : follows F γ D) (hd : 1 < D) (hs : 0 < s) (hi : ∀ a ∈ Icc s (D*s), 0 < H (γ a))
    (hl : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 v)) (hv : F v = v) : v = 0 := by
  apply hf.fixed v hv
  apply score_limit hf.continuous hs _ hl
  intro t ht hu
  obtain ⟨n,hn⟩ := time_reaches hd ht s
  exact arc_positive hc hf he hd hs hi ht (hu.trans (by nlinarith)) hn

end LeanLibrary.ArcBarrier
