module

public import LeanLibrary.ComplexDynamics.Tuning.Semicontinuity

/-! Continuity of marked straightening at every nonroot point with a boundary or hyperbolic target. -/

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

/-- The uniform charts exist on the full marked return locus, including
at parameters with no known nonrepelling orbit. -/
theorem parameter_uniform_normal (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w) (M : Geometry c α β m x y U D V) :
    UniformNormalCharts (fun a => (quadraticMap a)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D)
      (parameter hw) c := by
  obtain ⟨_,_,_,_,_,_,N,H,hH⟩ := (parameter_spec hw c).resolve_left fun h => hn h.1
  have he := (M.unique_piece N.marked).2.2
  rw [← he,← M.thick.exactSet] at hH
  obtain ⟨W,k,R,ho,hi,hk,hs⟩ := stable_extension (Y:=fun a => (quadraticMap a)^[m+1])
    M.restriction.1 (smooth_iterate _) (fun a => (differentiable_quadraticMap a).iterate _)
  have hc := continuous_subtype_val.tendsto c
  refine uniform_normal_of_bounded (R:=R) (joint_continuity _).1 hH.topological ho hi hk ?_
  filter_upwards [hc.eventually_ne hn,hc.eventually hs,hc.eventually (trapped_upper M ho hi)]
    with a hne hp hu
  obtain ⟨_,_,_,_,_,_,G,L,hL⟩ := (parameter_spec hw a).resolve_left fun h => hne h.1
  exact hp hL (parameter hw a).property (hu G.marked)

theorem parameter_normal (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w) (M : Geometry c α β m x y U D V) :
    NormalCharts (fun a => (quadraticMap a)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D)
      (parameter hw) c :=
  (parameter_uniform_normal hw c hn M).normal

/-- Continuity is relative to the **whole** return locus. In particular
no hypothesis is made about the dynamics of approaching parameters. -/
theorem parameter_continuous (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w)
    (hd : (parameter hw c : ℂ) ∈ frontier mandelbrotSet ∨
      ∃ n, (parameter hw c : ℂ) ∈ locus n) :
    ContinuousAt (parameter hw) c := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := (parameter_spec hw c).resolve_left fun h => hn h.1
  rw [← M.thick.exactSet] at hH
  exact (parameter_normal hw c hn M).continuous (joint_continuity _).1 hH hd

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

/-- In particular, every point of the countable union other than the
initial root is a point of continuity in the entire level locus. -/
theorem tail_continuity (h : SatelliteChain p B θ roots)
    {c : levelLocus S i} (hc : (c : ℂ) ∈ ⋃ j ≥ i, closure (B (j+1)))
    (hn : (c : ℂ) ≠ roots i) :
    ContinuousAt (parameter (S i).data.wake) c :=
  parameter_continuous (S i).data.wake c hn
    (tail_dichotomy h hc (show LevelGraph S i c (parameter (S i).data.wake c) from
      parameter_spec (S i).data.wake c))

/-- The converse direction for a boundary target. Even if nothing is
known about the dynamics at the base, convergence *to* the boundary
identifies the limiting parameter. -/
theorem boundary_cluster (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w)
    {A : ℕ → returnLocus α β m w} (ha : Tendsto A atTop (𝓝 c))
    (ht : Tendsto (fun j => (parameter hw (A j) : ℂ)) atTop (𝓝 d))
    (hd : d ∈ frontier mandelbrotSet) : (parameter hw c : ℂ) = d := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := (parameter_spec hw c).resolve_left fun h => hn h.1
  rw [← M.thick.exactSet] at hH
  obtain ⟨s,L,G,hs,hl⟩ := parameter_normal hw c hn M A ha
  obtain ⟨t,ht',hg⟩ := hl.chart (joint_continuity _).1
    (tendsto_subtype_rng.mp (ha.comp hs.tendsto_atTop)) (parameter hw c).property hH.topological
  obtain rfl := tendsto_nhds_unique ht' (ht.comp hs.tendsto_atTop)
  exact (boundary_charts hd hl.plane hH.plane hg hH.topological).1.symm

theorem boundary_preimage_closed (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w)
    (hc : c ∈ closure {a | (parameter hw a : ℂ) ∈ frontier mandelbrotSet}) :
    (parameter hw c : ℂ) ∈ frontier mandelbrotSet := by
  obtain ⟨A,hA,ha⟩ := mem_closure_iff_seq_limit.mp hc
  obtain ⟨t,ht,s,hs,h⟩ := isCompact_mandelbrotSet.tendsto_subseq
    (x:=fun j => (parameter hw (A j) : ℂ)) (fun j => (parameter hw (A j)).property)
  have he : t ∈ frontier mandelbrotSet :=
    isClosed_frontier.mem_of_tendsto h (.of_forall fun j => hA (s j))
  rwa [boundary_cluster hw c hn (ha.comp hs.tendsto_atTop) h he]

theorem closed_boundary_locus (hw : WakeData α β m w) :
    IsClosed {a | (parameter hw a : ℂ) ∈ frontier mandelbrotSet} := by
  apply isClosed_of_closure_subset
  intro c hc
  by_cases hn : (c : ℂ) = w
  · have hh : (parameter hw c : ℂ) = 1/4 :=
      (parameter_iff hw c (d:=1/4)).mpr (.inl ⟨hn,rfl⟩)
    change (parameter hw c : ℂ) ∈ frontier mandelbrotSet
    rw [hh]
    have hf : IsFixedPt (quadraticMap (1/4)) (1/2) := by
      change ((1:ℂ)/2)^2 + 1/4 = 1/2
      norm_num
    refine neutral_boundary one_pos (norm_one (α:=ℂ))
      ⟨1/2,minimalPeriod_eq_one_iff_isFixedPt.mpr hf,?_⟩
    change deriv (quadraticMap (1/4)) (1/2) = 1
    rw [deriv_quadraticMap]
    norm_num
  exact boundary_preimage_closed hw c hn hc

end LeanLibrary.Tuning
