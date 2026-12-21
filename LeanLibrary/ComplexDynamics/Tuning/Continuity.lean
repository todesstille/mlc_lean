module

public import LeanLibrary.ComplexDynamics.Tuning.Limits
public import LeanLibrary.ComplexDynamics.Tuning.Injectivity

/-! Continuity test on the full return locus of each level of a satellite chain. -/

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

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

theorem tail_dichotomy (h : SatelliteChain p B θ roots)
    (hc : c ∈ ⋃ j ≥ i, closure (B (j+1))) (hg : LevelGraph S i c d) :
    d ∈ frontier mandelbrotSet ∨ ∃ n, d ∈ locus n := by
  obtain ⟨j,hj,hc,hn⟩ := choose_level h hc
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  obtain ⟨t,ht,_,hl⟩ := descendant_label h hg hj hc hn hF h1
  have hp := all_positive h
  have hm := Nat.div_pos ((all_strict h hp).monotone (Nat.succ_le_succ hj)) (hp (i+1))
  rcases (disk_norm ht).eq_or_lt with he | he
  · exact Or.inl (neutral_boundary hm he hl)
  obtain ⟨x,hx,hv⟩ := hl
  exact Or.inr ⟨_,x,hm,hx,hv.symm ▸ he⟩

/-- At each nonroot point in the union, the normality test suffices
for continuity in the full return locus. Points of an approaching
sequence are not required to lie on any of the chosen components. -/
theorem tail_continuity_of_normal (h : SatelliteChain p B θ roots)
    {c : levelLocus S i} (hc : (c : ℂ) ∈ ⋃ j ≥ i, closure (B (j+1)))
    (hn : (c : ℂ) ≠ roots i)
    (hs : NormalCharts (fun a => (quadraticMap a)^[p (i+1)]) (valueSet S i c)
      (parameter (S i).data.wake) c) :
    ContinuousAt (parameter (S i).data.wake) c := by
  have hg : LevelGraph S i c (parameter (S i).data.wake c) :=
    parameter_spec (S i).data.wake c
  obtain ⟨H,hH⟩ := hg.chart hn
  exact hs.continuous (joint_continuity _).1 hH (tail_dichotomy h hc hg)

end LeanLibrary.Tuning
