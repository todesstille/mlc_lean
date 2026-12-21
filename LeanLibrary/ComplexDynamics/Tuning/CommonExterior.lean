module

public import LeanLibrary.ComplexDynamics.Tuning.CopyBoundary

/-! The common exterior coordinate in the moving collar. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet
variable {e : ℂ → ℂ} {A : Set ℂ}
variable {G H : ℂ ≃ₜ ℂ} {g u v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x d : ℂ}
variable {B : Set ℂ} {P : ℂ → ℂ} {Q : ℂ ≃ₜ ℂ}
variable {n : ℕ} {c : ℂ}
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

open LeanLibrary.ExternalCoordinate LeanLibrary.ParameterAnalyticity

/-- Inverse in the scaled disk, normalized to radius one. -/
def highInput (d : ℂ) := invFunOn (highPoint d (basinSeries d)) puncturedBall

theorem input_data (hz : z ∈ aboveCritical d) :
    highInput d z ∈ puncturedBall ∧ highPoint d (basinSeries d) (highInput d z) = z := by
  obtain ⟨v,hv,rfl⟩ := (high_bijection d).surjOn hz
  have he : highInput d (highPoint d (basinSeries d) v) = v :=
    (high_bijection d).invOn_invFunOn.1 hv
  rw [he]
  exact ⟨hv,rfl⟩

theorem input_regular (hz : z ∈ aboveCritical d) :
    AnalyticAt ℂ (highInput d) z ∧ deriv (highInput d) z ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := (high_bijection d).surjOn hz
  have ha := high_analytic (basin_series d) v hv
  exact inverse_regular_at punctured_open hv ha
    ((exists_injOn_nhds_iff_deriv_ne_zero ha).mp
      ⟨_,punctured_open.mem_nhds hv,(high_bijection d).injOn⟩)
    (high_bijection d).invOn_invFunOn.1

theorem unit_radius (hd : d ∈ mandelbrotSet) : basinRadius d = 1 := by
  simp [basinRadius,connected_zero hd]

theorem input_square (hd : d ∈ mandelbrotSet) (hz : z ∈ aboveCritical d) :
    highInput d (quadraticMap d z) = highInput d z ^ 2 := by
  obtain ⟨hv,he⟩ := input_data hz
  have hh : quadraticMap d z = highPoint d (basinSeries d) (radiusStep d (highInput d z)) :=
    (congrArg (quadraticMap d) he.symm).trans (high_iterate (basin_series d) hv 1)
  rw [hh]
  exact ((high_bijection d).invOn_invFunOn.1 (scaled_punctured d hv)).trans
    (by simp [radiusStep,unit_radius hd])

theorem input_gap (hd : d ∈ mandelbrotSet) (ho : IsOpen U) (hi : filled d ⊆ U) :
    ∃ r < (1:ℝ), ∀ z ∉ U, z ∈ aboveCritical d ∧ ‖highInput d z‖ ≤ r := by
  have h (z) (hz : z ∉ U) : z ∈ aboveCritical d := by
    change potential d 0 < potential d z
    rw [connected_zero hd]
    exact lt_of_le_of_ne (Polynomial.dynamicalGreen_nonneg (by simp) _)
      (fun he => hz (hi (potential_zero.mp he.symm)))
  let K := closedBall (0:ℂ) 8 \ U
  have hk : IsCompact K := (isCompact_closedBall _ _).diff ho
  have hu : ∃ r < (1:ℝ), ∀ z ∈ K, ‖highInput d z‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with he|he
    · exact ⟨0,one_pos,by simp [he]⟩
    have hc : ContinuousOn (highInput d) K :=
      continuousOn_of_forall_continuousAt fun z hz => (input_regular (h _ hz.2)).1.continuousAt
    obtain ⟨z,hz,hh⟩ := hk.exists_isMaxOn he hc.norm
    exact ⟨_,mem_ball_zero_iff.mp (input_data (h _ hz.2)).1.1,fun _ ha => hh ha⟩
  obtain ⟨r,hr,hb⟩ := hu
  refine ⟨max r (1/2),max_lt hr (by norm_num),fun z hz => ⟨h _ hz,?_⟩⟩
  by_cases hn : ‖highInput d z‖ ≤ 1/2
  · exact le_max_of_le_right hn
  obtain ⟨hv,he⟩ := input_data (h _ hz)
  have he' : ‖z‖ ≤ 8 := by
    have hh := (basin_series d).bound _ hv.1
    have hw := congrArg norm he
    rw [highPoint,unit_radius hd,ofReal_one,one_mul,norm_div] at hw
    rw [← hw]
    exact (div_le_iff₀ (by linarith : 0 < ‖highInput d z‖)).mpr (by linarith)
  exact le_max_of_le_left (hb z ⟨mem_closedBall_zero_iff.mpr he',hz⟩)

/-- Use a single analytic coordinate from the central chart for all
nearby escaping parameters. The preimage of a fixed exterior coordinate
moves by the prescribed change of variables on the seam. -/
theorem exterior_input_match (hd : d ∈ mandelbrotSet) (hc : IsPreconnected E)
    (hg : Continuous g) (hm : MapsTo g E E)
    (hG : Semiconj G g (quadraticMap d))
    (hQ : ∀ z ∈ E, Q (g z) = quadraticMap b (Q z))
    (hb : ∀ z, ‖G z - Q z‖ ≤ C) (hC : 0 ≤ C)
    (ha : ∀ z ∈ E, G z ∈ aboveCritical d ∧ ‖highInput d (G z)‖ < basinRadius b) :
    ∀ z ∈ E, ∃ v ∈ puncturedBall, highPoint b (basinSeries b) v = Q z ∧
      (basinRadius b : ℂ)*v = highInput d (G z) := by
  let u := fun z => highInput d (G z)
  let v := fun z => u z / (basinRadius b:ℂ)
  let P := highPoint b (basinSeries b) ∘ v
  have hr := (basin_range b).1
  have hn := ofReal_ne_zero.mpr hr.ne'
  have hv (z) : (basinRadius b : ℂ) * v z = u z := mul_div_cancel₀ _ hn
  have hi : MapsTo v E puncturedBall := by
    intro z hz
    refine ⟨mem_ball_zero_iff.mpr ?_,mem_singleton_iff.not.mpr
      (div_ne_zero (mem_singleton_iff.not.mp (input_data (ha z hz).1).1.2) hn)⟩
    rw [show v z = u z / (basinRadius b:ℂ) from rfl,norm_div,norm_real,Real.norm_of_nonneg hr.le,
      div_lt_one hr]
    exact (ha z hz).2
  have he (z) (hz : z ∈ E) : v (g z) = radiusStep b (v z) := by
    apply mul_left_cancel₀ hn
    rw [hv,radiusStep,← mul_assoc,← pow_two,← mul_pow,hv]
    unfold u
    rw [hG,input_square hd (ha _ hz).1]
  have hP (z) (hz : z ∈ E) : P (g z) = quadraticMap b (P z) := by
    rw [show P (g z) = highPoint b (basinSeries b) (v (g z)) from rfl,he z hz]
    exact (high_iterate (basin_series b) (hi hz) 1).symm
  have hc' : ContinuousOn u E := continuousOn_of_forall_continuousAt fun z hz =>
    (input_regular (ha z hz).1).1.continuousAt.comp G.continuous.continuousAt
  have hp : ContinuousOn P E :=
    (high_analytic (basin_series b)).continuousOn.comp (hc'.div_const _) hi
  have hfar (z) (hz : z ∈ E) : Tendsto (fun n : ℕ => P (g^[n] z)) atTop (cobounded ℂ) := by
    refine (high_escapes ((high_bijection b).mapsTo (hi hz))).congr'
      (.of_forall fun i => ?_)
    change (quadraticMap b)^[i] (P z) = P (g^[i] z)
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hP _ (hm.iterate _ hz)]
  have heq : EqOn P Q E := by
    refine bounded_agreement (C:=160 / basinRadius b + 160 + C) hc hg hm hp
      Q.continuous.continuousOn hfar hP hQ
      (fun z hz => high_nonzero ((high_bijection b).mapsTo (hi hz))) (by positivity) ?_
    intro z hz
    obtain ⟨hz',he'⟩ := input_data (ha z hz).1
    have h₁ := pole_error b (hi hz)
    rw [hv] at h₁
    have h₂ := pole_error d hz'
    rw [he',unit_radius hd,ofReal_one,one_mul,div_one] at h₂
    change ‖G z - (u z)⁻¹‖ ≤ 160 at h₂
    have h₃ := norm_sub_le_of_le h₁ h₂
    rw [sub_sub_sub_cancel_right] at h₃
    exact (norm_sub_le_norm_sub_add_norm_sub _ (G z) _).trans (add_le_add h₃ (hb z))
  exact fun z hz => ⟨v z,hi hz,heq hz,hv z⟩
variable {σ : ℂ → ℂ} {Z₁ Z₂ : ℂ → ℂ ≃ₜ ℂ} {Y : ℂ → ℂ → ℂ}
local notation "Fam" => ParameterFamily α β m w S σ Z₁ Z₂ Y g A B W x k R
local notation "Seam" => MovingSeam m c S Z₁ Y A W

/-- On the fixed exterior the transition to the high dynamical chart
has no ambiguity of roots of unity. -/
theorem ParameterFamily.external_coordinates (h : Fam) (s : Seam) (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) :
    (∀ z ∈ Aᶜ, Z₂ c z ∈ aboveCritical (σ c)) ∧
    ∀ᶠ t in 𝓝 c, ∀ z ∈ Aᶜ, ∃ v ∈ puncturedBall,
      highPoint (σ t) (basinSeries (σ t)) v = Z₂ t (Z₁ t z) ∧
      (basinRadius (σ t) : ℂ)*v = highInput (σ c) (Z₂ c z) := by
  have hd := (h.test c s.center).mpr hc
  have hp := h.patches c s.center
  have hi : filled (σ c) ⊆ Z₂ c '' interior A := by
    rw [← hp.chart.1.chart.topological.filled_image]
    exact image_mono (fun _ hz => s.core (hz 0))
  obtain ⟨r,hr,hu⟩ := input_gap hd ((Z₂ c).isOpenMap _ isOpen_interior) hi
  have ha (z) (hz : z ∈ Aᶜ) := hu (Z₂ c z) (fun hn =>
    hz (interior_subset ((Z₂ c).injective.mem_set_image.mp hn)))
  refine ⟨fun z hz => (ha z hz).1,?_⟩
  have hr' : r < basinRadius (σ c) := by rwa [unit_radius hd]
  have hb := (continuous_basin_radius.continuousAt.comp
    ((h.continuous hw).continuousAt (h.domain.mem_nhds s.center)))
  obtain ⟨V,e⟩ := hp.extension
  rw [s.base,image_id] at e
  have he (z) (hz : z ∈ Aᶜ) : Y c z = g z := by
    simpa only [s.base,id_eq] using hp.outside z hz
  have hm := e.exit.mono_right (compl_subset_compl.mpr (e.encloses.trans e.contained))
  filter_upwards [h.domain.mem_nhds s.center,hb.eventually (eventually_gt_nhds hr')] with t ht ht'
  have ht'' := h.patches t ht
  let Q := (Z₁ t).trans (Z₂ t)
  have hQ (z) (hz : z ∈ Aᶜ) : Q (Y c z) = quadraticMap (σ t) (Q z) := by
    change Z₂ t (Z₁ t (Y c z)) = quadraticMap _ (Z₂ t (Z₁ t z))
    rw [ht''.fixed (e.exit hz),id_eq,he _ hz,← ht''.outside z hz,ht''.chart.1.globalEq]
  obtain ⟨b,hb⟩ := hp.chart.1.slope
  obtain ⟨a,ha'⟩ := ht''.chart.1.slope
  have hq : Tendsto (fun z => Q z - x*z) (cobounded ℂ) (𝓝 a) := by
    refine ha'.congr' ?_
    filter_upwards [isBounded_def.mp e.outer.isBounded] with z hz
    simp only [Q,Homeomorph.trans_apply,ht''.fixed hz,id_eq]
  obtain ⟨C,hC,hb'⟩ := difference_bound (G:=Z₂ c) (H:=Q) (b:=b-a)
    (by simpa only [sub_sub_sub_cancel_right] using hb.sub hq)
  exact exterior_input_match hd s.exterior e.smooth.continuous hm hp.chart.1.globalEq
    hQ hb' hC (fun z hz => ⟨(ha _ hz).1,(ha _ hz).2.trans_lt ht'⟩)

end Variation

end LeanLibrary.Tuning
