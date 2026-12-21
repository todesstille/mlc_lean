module

public import LeanLibrary.ComplexDynamics.Tuning.BoundaryIndex
public import LeanLibrary.ComplexDynamics.Tuning.IndexTransport

/-! The first escape produces a positive local index. This gives
uniqueness among all boundary sources. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a t z : ℂ} {R : ℝ} {U : Set ℂ} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet
variable {f : ℂ → ℂ} {A : Set ℂ}
variable {g u v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E : Set ℂ} {x : ℂ}
variable {B D J : Set ℂ} {L : ℂ ≃ₜ ℂ}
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

open LeanLibrary.ExternalCoordinate LeanLibrary.ParameterAnalyticity

open LocalDegree
variable {σ : ℂ → ℂ} {Z₁ Z₂ : ℂ → ℂ ≃ₜ ℂ} {Y : ℂ → ℂ → ℂ}
local notation "Fam" => ParameterFamily α β m w S σ Z₁ Z₂ Y g A B W x k R
local notation "Seam" => MovingSeam m c S Z₁ Y A W

/-- Sample the critical value under the polynomial return, before any
extension is applied. -/
def sampleValue (m j : ℕ) (t : ℂ) := ((quadraticMap t)^[m+1])^[j] t

theorem sampleValue_analytic (m j : ℕ) : AnalyticOnNhd ℂ (sampleValue m j) S := by
  intro t _
  have hf := (moving_iterate (U:=univ) differentiableOn_id ((m+1)*j)).analyticOnNhd isOpen_univ
  simp only [iterate_mul] at hf
  exact hf t trivial

def pulledSample (m j : ℕ) (L : ℂ → ℂ ≃ₜ ℂ) (t : ℂ) :=
  (L t).symm (sampleValue m j t)

theorem sample_continuous (h : Fam) (s : Seam) (j : ℕ) (ht : t ∈ S) :
    ContinuousAt (pulledSample m j Z₁) t :=
  LocalDegree.inverse_motion (L:=Z₁) ((sampleValue_analytic m j) t ht).continuousAt
    (fun z => ((h.analytic z).analyticOnNhd h.domain t ht).continuousAt)
    (eventually_of_mem (h.domain.mem_nhds ht) s.small)

theorem sample_test (h : Fam) (ht : t ∈ S) :
    σ t ∈ mandelbrotSet ↔ ∀ i, pulledSample m i Z₁ t ∈ A := by
  have hh := h.patches _ ht
  rw [hh.parameter_test (h.mark _ ht),← hh.exactSet]
  constructor
  · intro hs i
    obtain ⟨z,hz,he⟩ := hs i
    change Z₁ t z = sampleValue m i t at he
    rw [pulledSample,← he,Homeomorph.symm_apply_apply]
    exact hz
  exact fun hs i => ⟨_,hs i,(Z₁ t).apply_symm_apply _⟩

/-- At the first strictly exterior iterate, all earlier steps are valid
on a neighborhood of the parameter. Earlier hits on the seam are covered
by the open overlap of the two formulas. -/
theorem first_exit (h : Fam) (s : Seam) (ht : t ∈ S) (he : σ t ∈ escapingParameters) :
    ∃ j : ℕ, ∀ᶠ u in 𝓝 t, pulledSample m j Z₁ u ∈ Aᶜ ∧
      (Y u)^[j] u = sampleValue m j u := by
  classical
  have hx : ∃ j, pulledSample m j Z₁ t ∉ A :=
    not_forall.mp (mt (sample_test h ht).mpr he)
  let j := Nat.find hx
  have hj : pulledSample m j Z₁ t ∉ A := Nat.find_spec hx
  obtain ⟨J,ho,hi,hh⟩ := s.overlap
  have hprev : ∀ᶠ u in 𝓝 t, ∀ i ∈ Iio j, pulledSample m i Z₁ u ∈ J := by
    apply (eventually_all_finite (finite_Iio j)).mpr
    intro i hi'
    exact (sample_continuous h s i ht).eventually
      (ho.eventually_mem (hi (not_not.mp (Nat.find_min hx hi'))))
  refine ⟨j,?_⟩
  filter_upwards [h.domain.mem_nhds ht,hprev,
    (sample_continuous h s j ht).eventually (s.closed.isOpen_compl.eventually_mem hj)]
    with u hu hp hu'
  refine ⟨hu',?_⟩
  suffices hh' : ∀ i ≤ j, (Y u)^[i] u = sampleValue m i u from hh' j le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := hh u hu _ (hp i hi)
    rw [pulledSample,Homeomorph.apply_symm_apply] at he
    rw [iterate_succ_apply',ih (Nat.le_of_succ_le hi),he]
    exact (iterate_succ_apply' _ _ _).symm

theorem external_sample (h : Fam) {j : ℕ} (ht : t ∈ S) (he : σ t ∈ escapingParameters)
    (hv : (Y t)^[j] t = sampleValue m j t)
    (ha : ∃ v ∈ puncturedBall, highPoint (σ t) (basinSeries (σ t)) v =
      Z₂ t (Z₁ t (pulledSample m j Z₁ t)) ∧ (basinRadius (σ t) : ℂ)*v =
        highInput (σ c) (Z₂ c (pulledSample m j Z₁ t))) :
    highInput (σ c) (Z₂ c (pulledSample m j Z₁ t)) = parameterCoord (σ t) ^ (2^j) := by
  obtain ⟨v,hv',hh,hi⟩ := ha
  obtain ⟨hz,hz'⟩ := critical_data he
  rw [pulledSample,Homeomorph.apply_symm_apply,← hv,
    (h.patches _ ht).chart.1.globalEq.iterate_right j,h.mark _ ht] at hh
  have h₁ := high_iterate (basin_series (σ t)) hz j
  rw [hz'] at h₁
  have h₂ := (high_bijection (σ t)).injOn hv' (step_domain (σ t) hz j) (hh.trans h₁)
  rw [← hi,h₂,step_power]
  rfl

/-- The exit index is positive. We compare the same holomorphic graph
with a fixed exterior point moving in the parameter. If they coincided
on a neighborhood, they would also coincide at the central nonescaping
parameter, which is impossible. -/
theorem ParameterFamily.positive_near (h : Fam) (s : Seam) (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) :
    ∀ᶠ t in 𝓝 c, σ t ∈ escapingParameters → Positive (fun u => σ u - σ t) t := by
  obtain ⟨hhigh,hcoords⟩ := h.external_coordinates s hw hc
  obtain ⟨D,hD,ho,hcD⟩ := _root_.mem_nhds_iff.mp hcoords
  have hc' := (h.test c s.center).mpr hc
  filter_upwards [h.domain.mem_nhds s.center,ho.mem_nhds hcD] with t ht htD
  intro he
  obtain ⟨j,hj⟩ := first_exit h s ht he
  have hx := hj.self_of_nhds.1
  let v := pulledSample m j Z₁
  have hv : ∀ᶠ u in 𝓝 t, ContinuousAt v u :=
    eventually_of_mem (h.domain.mem_nhds ht) fun u hu => sample_continuous h s j hu
  have hp : Positive (fun u => v u - v t) t := by
    refine moving_crossing (f:=sampleValue m j) (L:=Z₁) (sampleValue_analytic m j)
      (fun z => (h.analytic z).analyticOnNhd h.domain) s.small h.domain s.connected ht
      ⟨c,s.center,?_⟩
    intro heq
    have hh := (sample_test h s.center).mp hc' j
    rw [pulledSample,heq,Homeomorph.symm_apply_apply] at hh
    exact hx hh
  have hG := (h.patches _ s.center).chart.1.chart.plane
  have hp' := plane_change hG hv hp
  have hi := input_regular (hhigh _ hx)
  have ha := (analytic_change (f:=fun a => Z₂ c (v a)) (c:=t) hi.1 hi.2
    (hv.mono fun _ hy => (Z₂ c).continuous.continuousAt.comp hy)).mpr hp'
  have hσ : ∀ᶠ u in 𝓝 t, ContinuousAt σ u :=
    eventually_of_mem (h.domain.mem_nhds ht) fun u hu =>
      (h.continuous hw).continuousAt (h.domain.mem_nhds hu)
  have hq : ∀ᶠ u in 𝓝 t, highInput (σ c) (Z₂ c (v u)) = (parameterCoord ^ (2^j : ℕ)) (σ u) := by
    filter_upwards [hj,ho.mem_nhds htD,h.domain.mem_nhds ht,
      hσ.self_of_nhds.eventually (escaping_open.eventually_mem he)] with u hu hu' hs' he'
    exact external_sample h hs' he' hu.2 (hD hu' _ hu.1)
  have hder : deriv (parameterCoord ^ (2^j : ℕ)) (σ t) ≠ 0 := by
    rw [deriv_pow (parameter_analytic _ he).differentiableAt]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity))
      (pow_ne_zero _ (mem_singleton_iff.not.mp (parameter_maps he).2)))
      (parameter_regular parameter_injective he)
  apply (analytic_change ((parameter_analytic _ he).pow (2^j)) hder hσ).mp
  exact ha.congr (hq.mono fun u hu => congrArg₂ (· - ·) hu hq.self_of_nhds)

theorem positive_exterior (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) (hne : c ≠ w) : PositiveExterior α β m w c := by
  obtain ⟨S,σ,_,_,_,_,_,_,_,_,_,_,s,h⟩ := family_with_seam hw hc hne
  let E := {t | σ t ∈ escapingParameters → Positive (fun u => σ u - σ t) t}
  refine ⟨S ∩ E,σ,inter_mem (h.domain.mem_nhds s.center) (h.positive_near s hw hc),
    (h.continuous hw).mono inter_subset_left,fun t ht => h.test t ht.1,
    fun t ht => h.agrees t ht.1,?_⟩
  intro t ht hn
  exact ht.2 (mt (h.test t ht.1).mp hn)

end Variation

end LeanLibrary.Tuning
