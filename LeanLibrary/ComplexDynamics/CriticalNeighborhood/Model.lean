module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains

theorem larger_model {h φ : ℂ → ℂ} (r : Represents h φ)
    (hp : ∀ v : ℂ, ‖v‖ ≤ 3/40 → ∃ z, ‖z‖ ≤ 1/10 ∧ normalized φ z = v)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (3/20)) :
    ∃ z ∈ ball (0 : ℂ) (1/3), φ z = w ∧ h w = model z := by
  -- BEGIN PROOF
  have hw' := mem_ball_zero_iff.mp hw
  have hn : ‖-w / 2‖ ≤ 3 / 40 := by
    rw [norm_div, norm_neg]
    norm_num
    linarith
  obtain ⟨x, hx, he⟩ := hp (-w / 2) hn
  have hdom := diskParam_geometry.2.2 (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < 1))
  have hφ : φ (diskParam x) = w := by
    unfold normalized at he
    linear_combination (-2 : ℂ) * he
  refine ⟨diskParam x, disk_third hx, hφ, ?_⟩
  have hmodel := r.equation hdom
  change h (φ (diskParam x)) = model (diskParam x) at hmodel
  simpa only [hφ] using hmodel
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
