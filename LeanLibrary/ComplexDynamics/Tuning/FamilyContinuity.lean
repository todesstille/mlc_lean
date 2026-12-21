module

public import LeanLibrary.ComplexDynamics.Tuning.LocalFamily

/-! Continuity of the local straightening family across the escape locus.
Passing to the limit requires only continuity of the moving seam at
each fixed dynamical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a b z : ℂ} {R C : ℝ} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet
variable {e : ℂ → ℂ} {A : Set ℂ}
variable {G H : ℂ ≃ₜ ℂ} {g v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {V : Set ℂ} {x d : ℂ}
variable {B : Set ℂ} {P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}
variable {c : ℂ}
variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

open LeanLibrary.RepellingDisk LeanLibrary.ClosedReturnMap LeanLibrary.ReturnMembership
open LeanLibrary.BoundaryExtension LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.WindowTransport LeanLibrary.QuadraticContact

open LeanLibrary.ParameterHeight LeanLibrary.CriticalCoordinate LeanLibrary.ParameterContinuity
open LeanLibrary.HighPotential LeanLibrary.HighUniformization LeanLibrary.MandelbrotUniformization
open LeanLibrary.HighRayError LeanLibrary.ParameterRays LeanLibrary.HighSeriesLimit
open LeanLibrary.HighContraction LeanLibrary.HighStability LeanLibrary.HighInjectivity
open LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.NoIsolatedTips
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ExternalApproximants
variable {σ : ℂ → ℂ} {Z₁ Z₂ : ℂ → ℂ ≃ₜ ℂ} {Y : ℂ → ℂ → ℂ} {T : ℕ → ℂ}

local notation "Fam" => ParameterFamily α β m w S σ Z₁ Z₂ Y g A B W x k R

/-- In the moving coordinates of the source collar the choice of
which side of the seam to use is independent of the parameter. -/
theorem ParameterFamily.move (h : Fam) (ht : Tendsto T atTop (𝓝 c))
    (hs : ∀ i, T i ∈ S) (hc : c ∈ S) (z : ℂ) :
    Tendsto (fun i => Z₁ (T i) z) atTop (𝓝 (Z₁ c z)) ∧
    Tendsto (fun i => Y (T i) (Z₁ (T i) z)) atTop (𝓝 (Y c (Z₁ c z))) := by
  have hl := ((h.analytic z).differentiableAt (h.domain.mem_nhds hc)).continuousAt.tendsto.comp ht
  refine ⟨hl,?_⟩
  by_cases hz : z ∈ A
  · rw [← (h.patches c hc).inside (mem_image_of_mem (Z₁ c) hz)]
    exact ((smooth_iterate (m+1)).continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds hl)).congr' (.of_forall fun i =>
        (h.patches _ (hs i)).inside (mem_image_of_mem (Z₁ (T i)) hz))
  rw [(h.patches _ hc).outside _ hz]
  exact tendsto_const_nhds.congr' (.of_forall fun i => ((h.patches _ (hs i)).outside _ hz).symm)

/-- Subtracting the monic conjugacy equation at two distinct points
determines the translation. No critical points need to be chosen. -/
theorem moving_translation {Q : ℕ → ℂ ≃ₜ ℂ} {v : ℕ → ℂ}
    (h : Fam) (ht : Tendsto T atTop (𝓝 c))
    (hs : ∀ i, T i ∈ S) (hc : c ∈ S)
    (hl : TendstoLocallyUniformly (fun i z => Q i z) G atTop)
    (hv : ∀ i z, Z₂ (T i) z = x * Q i z + v i) :
    ∃ b, Tendsto v atTop (𝓝 b) := by
  have h₀ := h.move ht hs hc 0
  have h₁ := h.move ht hs hc 1
  have hq := hl.tendsto_comp G.continuous.continuousAt h₀.1
  have hr := hl.tendsto_comp G.continuous.continuousAt h₁.1
  have ha := hl.tendsto_comp G.continuous.continuousAt h₀.2
  have hb := hl.tendsto_comp G.continuous.continuousAt h₁.2
  have hn := sub_ne_zero.mpr (G.injective.ne ((Z₁ c).injective.ne zero_ne_one))
  refine ⟨_,((((ha.sub hb).div (hq.sub hr) hn).sub
    ((hq.add hr).const_mul x)).div_const 2).congr' (.of_forall fun i => ?_)⟩
  have he (z) := (h.patches _ (hs i)).chart.1.globalEq z
  simp only [hv,quadraticMap_def] at he
  let a := Z₁ (T i) 0
  let b := Z₁ (T i) 1
  have hn' := sub_ne_zero.mpr ((Q i).injective.ne ((Z₁ (T i)).injective.ne zero_ne_one))
  change ((Q i (Y (T i) a) - Q i (Y (T i) b)) / (Q i a - Q i b) -
    x * (Q i a + Q i b)) / 2 = v i
  apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
  rw [sub_eq_iff_eq_add]
  apply (div_eq_iff hn').mpr
  apply mul_left_cancel₀ h.nonzero
  linear_combination he a - he b

/-- Compactness retains the entire conjugacy equation and the slope.
It makes no assertion about the Beltrami coefficient on a limiting Julia set. -/
theorem ParameterFamily.compact (h : Fam) (ht : Tendsto T atTop (𝓝 c))
    (hs : ∀ i, T i ∈ S) (hc : c ∈ S) :
    ∃ (s : ℕ → ℕ) (H : ℂ ≃ₜ ℂ) (d b : ℂ), StrictMono s ∧ PlaneQC H ∧
      Tendsto (fun i => σ (T (s i))) atTop (𝓝 d) ∧
      TendstoLocallyUniformly (fun i z => Z₂ (T (s i)) z) H atTop ∧
      Tendsto (fun z => H z - x*z) (cobounded ℂ) (𝓝 b) ∧
      Semiconj H (Y c) (quadraticMap d) := by
  choose L v hv hsol using fun i => (h.patches _ (hs i)).chart.2
  obtain ⟨s,G,hst,hG,hl,hfar⟩ := principal_compact h.distortion hsol
  have ht' := ht.comp hst.tendsto_atTop
  have hs' (i) := hs (s i)
  obtain ⟨b,hb⟩ := moving_translation (Q:=L ∘ s) (v:=v ∘ s) h ht' hs' hc hl
    (fun i => hv (s i))
  let H := G.trans (affine x b h.nonzero)
  have hH : PlaneQC H := by
    obtain ⟨C,hC,hq⟩ := hG.bound
    exact ⟨⟨C,hC,fun A hA =>
      ⟨affine_qc (hq A hA).1 h.nonzero b,affine_inverse (fun S h => (hq S h).2) h.nonzero b hA⟩⟩,
      fun A z hz => affine_direct (hG.direct A z hz) h.nonzero b⟩
  have hlim : TendstoLocallyUniformly (fun i z => Z₂ (T (s i)) z) H atTop := by
    simp only [hv]
    exact affine_limit (P:=L ∘ s) hl (tendsto_const_nhds (x:=x)) hb
  have hσ : Tendsto (fun i => σ (T (s i))) atTop (𝓝 (H c)) :=
    (hlim.tendsto_comp H.continuous.continuousAt ht').congr'
      (.of_forall fun i => h.mark _ (hs' i))
  refine ⟨s,H,_,b,hst,hH,hσ,hlim,?_,?_⟩
  · have hinf := (hfar.const_mul x).add_const b
    rw [mul_zero,zero_add] at hinf
    exact hinf.congr' (.of_forall fun z => by
      change x * (G z - z) + b = x * G z + b - x*z
      ring)
  intro w
  obtain ⟨z,rfl⟩ := (Z₁ c).surjective w
  have hm := h.move ht' hs' hc z
  have ha := hlim.tendsto_comp H.continuous.continuousAt hm.1
  have hy := hlim.tendsto_comp H.continuous.continuousAt hm.2
  exact tendsto_nhds_unique (hy.congr' (.of_forall fun i =>
    (h.patches _ (hs' i)).chart.1.globalEq _)) ((ha.pow 2).add hσ)

theorem ParameterFamily.identify (h : Fam) (hw : WakeData α β m w)
    (ht : Tendsto T atTop (𝓝 c)) (hs : ∀ i, T i ∈ S) (hc : c ∈ S)
    (hH : PlaneQC H) (hd : Tendsto (fun i => σ (T i)) atTop (𝓝 d))
    (hl : TendstoLocallyUniformly (fun i z => Z₂ (T i) z) H atTop)
    (hb : Tendsto (fun z => H z - x*z) (cobounded ℂ) (𝓝 b))
    (he : Semiconj H (Y c) (quadraticMap d)) : σ c = d := by
  have hp := h.patches c hc
  have hG := hp.chart.1
  by_cases hm : σ c ∈ mandelbrotSet
  case neg => exact hG.escape_unique hm he hb
  obtain ⟨V,e⟩ := hp.extension
  have hH' := germ_straightens (G:=H) (d:=d) hm hG.chart.topological (by
    intro z hz
    rw [← hp.exactSet] at hz
    filter_upwards [e.domain.mem_nhds (e.encloses (hz 0))] with a ha
    rw [e.agrees ha,he])
  have hm' : d ∈ mandelbrotSet := by
    have hh : H c = d := tendsto_nhds_unique
      (hl.tendsto_comp H.continuous.continuousAt ht)
      (hd.congr' (.of_forall fun i => (h.mark _ (hs i)).symm))
    have hh' : d ∈ filled d := by
      rw [← hH'.filled_image]
      exact ⟨_,(hp.parameter_test (h.mark _ hc)).mp hm,hh⟩
    exact mem_mandelbrotSet_iff.mpr ((filled_iter_iff d 0 1).mp (by simpa [quadraticMap] using hh'))
  by_cases hi : d ∈ interior mandelbrotSet
  · have hh : StraightensTo α β m w c d := by
      apply (full_graph_compact hw).isClosed.mem_of_tendsto (ht.prodMk_nhds hd)
      filter_upwards [hd.eventually (mem_interior_iff_mem_nhds.mp hi)] with i hi
      exact h.agrees _ (hs i) ((h.test _ (hs i)).mp hi)
    exact (h.agrees c hc ((h.test c hc).mp hm)).unique hw hh
  exact (boundary_charts ⟨subset_closure hm',hi⟩ hH hG.chart.plane hH' hG.chart.topological).1.symm

/-- Continuity on the full open set, including approaches from escape
to any boundary point of the marked copy. -/
theorem ParameterFamily.continuous (h : Fam) (hw : WakeData α β m w) : ContinuousOn σ S := by
  apply continuousOn_of_forall_continuousAt
  intro c hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  obtain ⟨T,ht,hT⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (h.domain.eventually_mem hc))
  have hs i := (hT i).2
  obtain ⟨s,H,d,b,hst,hH,hd,hl,hb,he⟩ := h.compact ht hs hc
  have heq := h.identify (T:=T ∘ s) hw (ht.comp hst.tendsto_atTop)
    (fun i => hs (s i)) hc hH hd hl hb he
  rw [← heq] at hd
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hd ε hε).exists
  exact (hT (s i)).1 hi

end Variation

end LeanLibrary.Tuning
