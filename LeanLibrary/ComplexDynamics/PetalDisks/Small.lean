module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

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
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou

theorem deep_small {z : ℂ} {n : ℕ} {R : ℝ} (hr : 0 < R) (hd : deepEnough R n)
    (ht : 27/2 + n ≤ height z) :
    z ≠ 0 ∧ ‖z‖ ≤ radius ∧ 8 * R * ‖z‖ ≤ 1 := by
  -- BEGIN PROOF
  have hd' : 2000000 + 64 * R ≤ (n : ℝ) := hd
  have hp : z ∈ petal := by
    change 27/2 ≤ height z
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb := height_to_rate ht
  unfold rate at hb
  have hden : 0 < (27 : ℝ) + 2*n := by positivity
  have hr' : 0 < 32*R := by positivity
  have hsmall : ‖z‖ ≤ 4 / (32*R) :=
    hb.trans (div_le_div_of_nonneg_left (by norm_num) hr' (by linarith))
  refine ⟨(petal_bound hp).1, hb.trans ((div_le_iff₀ hden).mpr ?_), ?_⟩
  · norm_num [radius]
    linarith
  · have hh := (le_div_iff₀ hr').mp hsmall
    linarith
  -- END PROOF

end LeanLibrary.PetalDisks
