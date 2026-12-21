module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Interval
public import LeanLibrary.ComplexDynamics.RayQuadrant.Square
public import LeanLibrary.ComplexDynamics.RayQuadrant.Imaginary
public import LeanLibrary.ComplexDynamics.RayQuadrant.Sign
public import LeanLibrary.ComplexDynamics.RayQuadrant.Continue
public import LeanLibrary.ComplexDynamics.RayQuadrant.Initial
public import LeanLibrary.ComplexDynamics.RayQuadrant.Step
public import LeanLibrary.ComplexDynamics.RayQuadrant.Limit
public import LeanLibrary.ComplexDynamics.RayQuadrant.Transfer

public section
noncomputable section

namespace LeanLibrary.RayQuadrant

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

variable {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ}

theorem next_signs (hc : 0 < c.im) (h : RootChain c F) (n : ℕ)
    (hf : radiusSigns (F n)) : radiusSigns (F (n+1)) := by
  have hn : ∀ s ∈ Ioo (0 : ℝ) 1, ((F (n+1) s)^2).im < 0 := by
    intro s hs
    exact square_negative hc hs.1 (hf _ (small_square hs)).2
      (h.step n _ (real_disk ⟨hs.1.le,hs.2⟩))
  have hr := positive_real_part (h.valid (n+1)).analytic (h.valid (n+1)).start.2
    (fun _ hs => real_disk hs) (fun _ hs => (square_sign (hn _ hs)).1)
  intro s hs
  have hp := (square_sign (hn _ hs)).2 (hr s hs).le
  exact ⟨hp.1.le,hp.2.le⟩

theorem series_signs (hm : c ∈ mandelbrotSet) (hc : 0 < c.im) (h : ExternalSeries c g) :
    radiusSigns g := by
  obtain ⟨A,hA⟩ := chain_exists hm
  obtain ⟨s,f,hs⟩ := chain_subsequence hA (chain_locally_bounded hA)
  have hi := chain_signs hA constant_signs (next_signs hc hA)
  have hf := limit_signs hs hi (fun _ hw => real_disk hw)
  exact transfer_signs hf (unique_series (series_limit hA hs) h) (fun _ hw => real_disk hw)

end LeanLibrary.RayQuadrant
