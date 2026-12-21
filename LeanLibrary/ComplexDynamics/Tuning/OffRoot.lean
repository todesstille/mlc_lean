module

public import LeanLibrary.ComplexDynamics.Tuning.TargetLift

/-! Continuity of marked straightening off the root, without a dynamical hypothesis on the target. -/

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

variable {A : ℂ → ℂ ≃ₜ ℂ} {b₀ ε : ℕ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

/-- If a limit target were different, the transition from that target
back to the true one would generate a nonconstant analytic disk. Use its
small lifts to fix the filled set for the inverse charts. Their limit
would be hybrid, forcing equality by uniqueness. -/
theorem chart_target {A : ℕ → ℂ} {D : ℕ → Set ℂ}
    (hH : Realizes (Y c) K d H) (hd : d ∈ mandelbrotSet)
    (hL : ∀ i, Realizes (Y (A i)) (D i) (b₀ i) (L i))
    (hC : 1 ≤ C) (hB : ∀ i, Bound (L i).symm C)
    (h : ChartLimit Y K A b₀ L G) (ht : Tendsto b₀ atTop (𝓝 t))
    (hm : t ∈ mandelbrotSet) (hG : Straightens (Y c) K t G) : d = t := by
  by_contra hn
  have hj := transition_plane h.plane hH.plane
  have hc := transition_conjugacy hG hH.topological
  obtain ⟨B,hB',h1,_⟩ := conjugacy_disk hj hm hc
  obtain ⟨k,hk,R,hμ,_⟩ := coefficient_data hj (filled_compact t)
  have he := moving_trace hB' hk hμ (h1.trans_ne hn) hL hC hB h.plane h.convergence ht
  exact hn (hH.unique ((connected_iff hH.hybrid).mpr hd) (realize_inverse_trace hG h.plane he)).1

theorem UniformNormalCharts.continuous {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (h : UniformNormalCharts Y K χ c) (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Realizes (Y c) K (χ c) H) : ContinuousAt χ c := by
  apply tendsto_of_subseq_tendsto
  intro A ha
  obtain ⟨s,L,G,hs,hl,C,D,hC,hb⟩ := h A ha
  obtain ⟨t,ht,hg⟩ := hl.chart hf (tendsto_subtype_rng.mp (ha.comp hs.tendsto_atTop))
    (χ c).property hH.topological
  have hm := isClosed_mandelbrotSet.mem_of_tendsto ht
    (.of_forall fun i => (χ (A (s i))).property)
  have he := chart_target hH (χ c).property (D:=D) (fun i => (hb i).1) hC
    (fun i => (hb i).2) hl ht hm hg
  rw [← he] at ht
  exact ⟨s,tendsto_subtype_rng.mpr ht⟩

/-- All approaching parameters may vary over the whole marked locus.
This includes possible nonhyperbolic interior targets of positive area. -/
theorem continuous_off_root (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hn : (c : ℂ) ≠ w) : ContinuousAt (parameter hw) c := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := (parameter_spec hw c).resolve_left fun h => hn h.1
  rw [← M.thick.exactSet] at hH
  exact (parameter_uniform_normal hw c hn M).continuous (joint_continuity _).1 hH

end LeanLibrary.Tuning
