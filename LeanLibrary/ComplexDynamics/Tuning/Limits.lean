module

public import LeanLibrary.ComplexDynamics.Tuning.Trapping

/-! Identification of limits in the straightening graph, including Julia markings. -/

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

variable {A b : ℕ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

/-- Data to be extracted by a normal-family argument. No convergence of
parameters b, convergence of filled sets, or hybrid property of the
limit is part of the hypothesis. Only the equation uses a common domain. -/
structure ChartLimit (Y : ℂ → ℂ → ℂ) (K : Set ℂ) (A b : ℕ → ℂ)
    (L : ℕ → ℂ ≃ₜ ℂ) (G : ℂ ≃ₜ ℂ) : Prop where
  plane : PlaneQC G
  convergence : TendstoLocallyUniformly (fun i z => L i z) G atTop
  charts : ∀ᶠ i in atTop, ∃ D, Realizes (Y (A i)) D (b i) (L i)
  equation : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ i in atTop, ∀ z ∈ U,
    L i (Y (A i) z) = quadraticMap (b i) (L i z)

theorem ChartLimit.chart (h : ChartLimit Y K A b L G)
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (ha : Tendsto A atTop (𝓝 c)) (hd : d ∈ mandelbrotSet)
    (hH : Straightens (Y c) K d H) :
    ∃ t, Tendsto b atTop (𝓝 t) ∧ Straightens (Y c) K t G := by
  obtain ⟨U,hu,hk,he⟩ := h.equation
  have ht (z) (hz : z ∈ U) : Tendsto b atTop (𝓝 (G (Y c z) - (G z)^2)) := by
    have hu' : Tendsto (fun i => Y (A i) z) atTop (𝓝 (Y c z)) :=
      (hf.tendsto (c,z)).comp (ha.prodMk_nhds tendsto_const_nhds)
    have h1 := h.convergence.tendsto_comp G.continuous.continuousAt hu'
    have h2 := h.convergence.tendsto_comp (G.continuous.continuousAt (x:=z))
      (tendsto_const_nhds (x:=z))
    refine (h1.sub (h2.pow 2)).congr' ?_
    filter_upwards [he] with i hi
    simp [hi z hz,quadraticMap]
  have h0 := critical_filled hd
  rw [← hH.filled_image] at h0
  obtain ⟨x,hx,_⟩ := h0
  refine ⟨_,ht x (hk hx),germ_straightens hd hH ?_⟩
  intro z hz
  filter_upwards [hu.mem_nhds (hk hz)] with y hy
  exact (sub_eq_iff_eq_add'.mp (tendsto_nhds_unique (ht y hy) (ht x (hk hx))))

theorem ChartLimit.analytic (h : ChartLimit Y K A b L G)
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (ha : Tendsto A atTop (𝓝 c)) (hH : Realizes (Y c) K d H)
    (hx : Attracts n d x) : AnalyticAt ℂ (⇑(H.symm.trans G)) x := by
  obtain ⟨U,hu,hk,he⟩ := h.equation
  obtain ⟨V,hv,ho,hi,ht⟩ := common_trap hf hH.topological hx hu hk
  have hh : AnalyticAt ℂ (⇑H) (H.symm x) :=
    analytic_inside hH.hybrid.trace (mem_of_superset hv hi)
  have hh' := inverse_analytic hh
  rw [H.apply_symm_apply] at hh'
  have hg : DifferentiableOn ℂ (⇑G) V := by
    refine h.convergence.tendstoLocallyUniformlyOn.differentiableOn ?_ ho
    filter_upwards [ha.eventually ht,he,h.charts] with i hti hei hi'
    obtain ⟨D,hD⟩ := hi'
    exact fun z hz => (analytic_inside (f:=⇑(L i)) hD.hybrid.trace
      (mem_of_superset (ho.mem_nhds hz) (hti hD.topological hei))).differentiableAt.differentiableWithinAt
  exact (hg.analyticAt hv).comp hh'

/-- The two alternatives cover every boundary parameter and all
hyperbolic components. No density of hyperbolicity is used. -/
theorem ChartLimit.identify (h : ChartLimit Y K A b L G)
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (ha : Tendsto A atTop (𝓝 c)) (hH : Realizes (Y c) K d H)
    (hd : d ∈ frontier mandelbrotSet ∨ ∃ n, d ∈ locus n) :
    Tendsto b atTop (𝓝 d) ∧ Straightens (Y c) K d G ∧
      ∀ z, H z ∈ Dynamics.juliaSet (quadraticMap d) → H z = G z := by
  have hm : d ∈ mandelbrotSet := by
    rcases hd with hd | ⟨n,hn⟩
    · exact isClosed_mandelbrotSet.closure_eq ▸ hd.1
    · exact interior_subset (locus_interior n hn)
  obtain ⟨t,ht,hG⟩ := h.chart hf ha hm hH.topological
  have heq : d = t := by
    rcases hd with hd | ⟨n,x,hx⟩
    · exact (boundary_charts hd hH.plane h.plane hH.topological hG).1
    exact attracting_rigidity hx (transition_plane hH.plane h.plane)
      (transition_conjugacy hH.topological hG) (h.analytic hf ha hH hx)
  subst t
  exact ⟨ht,hG,julia_markings hm hH.plane h.plane hH.topological hG⟩

/-- Relative compactness of choices of charts at one point of a locus.
The common neighborhood is allowed to depend on the subsequence. -/
def NormalCharts (Y : ℂ → ℂ → ℂ) (K : Set ℂ) {E : Set ℂ} (χ : E → mandelbrotSet) (c : E) : Prop :=
  ∀ A : ℕ → E, Tendsto A atTop (𝓝 c) →
    ∃ (s : ℕ → ℕ) (L : ℕ → ℂ ≃ₜ ℂ) (G : ℂ ≃ₜ ℂ), StrictMono s ∧
      ChartLimit Y K (fun j => A (s j)) (fun j => χ (A (s j))) L G

theorem NormalCharts.continuous {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (h : NormalCharts Y K χ c) (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Realizes (Y c) K (χ c) H)
    (hd : (χ c : ℂ) ∈ frontier mandelbrotSet ∨ ∃ n, (χ c : ℂ) ∈ locus n) :
    ContinuousAt χ c := by
  apply tendsto_of_subseq_tendsto
  intro A ha
  obtain ⟨s,L,G,hs,hl⟩ := h A ha
  exact ⟨s,tendsto_subtype_rng.mpr (hl.identify hf
    (tendsto_subtype_rng.mp (ha.comp hs.tendsto_atTop)) hH hd).1⟩

end LeanLibrary.Tuning
