module

public import LeanLibrary.ComplexDynamics.Tuning.FixedNeighborhood

/-! Normalized conjugacies respect the full common high Böttcher domain,
including for disconnected filled Julia sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a z : ℂ} {C : ℝ}

open LeanLibrary.ReturnFilledSet
variable {A : Set ℂ}
variable {G : ℂ ≃ₜ ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {d : ℂ}
variable {F P : ℂ → ℂ} {L : ℂ ≃ₜ ℂ}
variable {n : ℕ} {c : ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary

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

/-- The error of the inverse Böttcher chart from its pole is bounded
on the entire open punctured disk, without a boundary extension. -/
theorem pole_error (c : ℂ) (hz : z ∈ puncturedBall) :
    ‖highPoint c (basinSeries c) z - ((basinRadius c : ℂ)*z)⁻¹‖ ≤ 160 / basinRadius c := by
  have hr := (basin_range c).1
  have hp := norm_pos_iff.mpr (mem_singleton_iff.not.mp hz.2)
  rw [highPoint,← one_div,← sub_div,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    div_le_iff₀ (mul_pos hr hp),← mul_assoc,div_mul_cancel₀ _ hr.ne']
  exact whole_disk_error hz.1

theorem high_escapes (hz : z ∈ aboveCritical c) :
    Tendsto (fun n : ℕ => (quadraticMap c)^[n] z) atTop (cobounded ℂ) := by
  have hh := (Polynomial.mem_escapingSet_iff_tendsto_norm_atTop
    (P:=quadraticPoly c) (by simp)).mp (above_escapes hz)
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa only [eval_quadraticPoly] using hh

/-- A topological conjugacy between quadratic polynomials respects
the critical point and the critical value. -/
theorem critical_marks (he : Semiconj G (quadraticMap c) (quadraticMap d)) :
    G 0 = 0 ∧ G c = d := by
  have h : G 0 = 0 := by
    obtain ⟨a,ha⟩ := G.surjective (-(G 0))
    have hb : quadraticMap c a = quadraticMap c 0 := by
      apply G.injective
      rw [he,he,ha,quadraticMap_def,quadraticMap_def,neg_sq]
    have h0 : a = 0 := by simpa [quadraticMap] using hb
    exact neg_eq_self.mp (by simpa [h0] using ha.symm)
  exact ⟨h,by simpa [quadraticMap,h] using he 0⟩

theorem reverse_conjugacy (he : Semiconj G (quadraticMap c) (quadraticMap d)) :
    Semiconj G.symm (quadraticMap d) (quadraticMap c) := by
  intro z
  apply G.injective
  rw [G.apply_symm_apply,he,G.apply_symm_apply]

theorem escape_conjugacy (he : Semiconj G (quadraticMap c) (quadraticMap d))
    (hc : c ∈ escapingParameters) : d ∈ escapingParameters := by
  have hh := (homeo_infinity G).comp (high_escapes (critical_above hc))
  have hi : Tendsto (fun n : ℕ => (quadraticMap d)^[n] d) atTop (cobounded ℂ) := by
    refine hh.congr' (.of_forall fun n => ?_)
    rw [comp_apply,he.iterate_right n,(critical_marks he).2]
  intro hd
  have h0 := (filled_iter_iff d 0 1).mpr (mem_mandelbrotSet_iff.mp hd)
  have h1 : d ∈ filled d := by simpa [quadraticMap] using h0
  obtain ⟨n,hn⟩ := ((tendsto_norm_cobounded_atTop.comp hi).eventually
    (eventually_gt_atTop 2)).exists
  exact hn.not_ge (radius_two hd ((filled_iter_iff d d n).mpr h1))
theorem scale_pole_input (hr : basinRadius c ≤ basinRadius d) (hz : z ∈ puncturedBall) :
    ((basinRadius c : ℂ) / (basinRadius d : ℂ)) * z ∈ puncturedBall := by
  have hc := (basin_range c).1
  have hd := (basin_range d).1
  have hdn := Complex.ofReal_ne_zero.mpr hd.ne'
  refine ⟨mem_ball_zero_iff.mpr ?_,mem_singleton_iff.not.mpr
    (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hdn)
      (mem_singleton_iff.not.mp hz.2))⟩
  change ‖((basinRadius c : ℂ) / (basinRadius d : ℂ)) * z‖ < 1
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hc.le,Real.norm_of_nonneg hd.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hd).mpr hr)).trans_lt
    (mem_ball_zero_iff.mp hz.1)

/-- Match two charts on the smaller of the two high domains. The only
normalization is a bounded displacement in dynamical coordinates. -/
theorem high_transport (he : Semiconj G (quadraticMap c) (quadraticMap d))
    (hb : ∀ z, ‖G z - z‖ ≤ C) (hr : basinRadius c ≤ basinRadius d) :
    ∀ z ∈ puncturedBall, highPoint d (basinSeries d)
      (((basinRadius c : ℂ) / (basinRadius d : ℂ)) * z) = G (highPoint c (basinSeries c) z) := by
  let a := (basinRadius c : ℂ) / (basinRadius d : ℂ)
  let L : ℂ → ℂ := fun z => a*z
  let F := highPoint c (basinSeries c)
  let P := highPoint d (basinSeries d)
  have hc := (basin_range c).1
  have hd := (basin_range d).1
  have hdn := Complex.ofReal_ne_zero.mpr hd.ne'
  have ha : (basinRadius d : ℂ)*a = (basinRadius c : ℂ) := mul_div_cancel₀ _ hdn
  have hl (z) : (basinRadius d : ℂ)*L z = (basinRadius c : ℂ)*z := by
    rw [show L z = a*z from rfl,← mul_assoc,ha]
  have hm : MapsTo L puncturedBall puncturedBall := by
    exact fun _ hz => scale_pole_input hr hz
  have hs : Semiconj L (radiusStep c) (radiusStep d) := by
    intro z
    dsimp only [L,radiusStep]
    rw [show (basinRadius d : ℂ) * (a*z)^2 = a*((basinRadius d : ℂ)*a)*z^2 by ring,ha,mul_assoc]
  have hL : Continuous L := continuous_const.mul continuous_id
  have hh : MapsTo (radiusStep c) puncturedBall puncturedBall :=
    fun z hz => step_domain c hz 1
  have hf : Continuous (radiusStep c) := by unfold radiusStep; fun_prop
  have eqF (z) (hz : z ∈ puncturedBall) : F (radiusStep c z) = quadraticMap c (F z) :=
    (high_iterate (basin_series c) hz 1).symm
  have eqP (z) (hz : z ∈ puncturedBall) : P (L (radiusStep c z)) = quadraticMap d (P (L z)) := by
    rw [hs]
    exact (high_iterate (basin_series d) (hm hz) 1).symm
  have hD : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have bound (z) (hz : z ∈ puncturedBall) :
      ‖P (L z) - G (F z)‖ ≤ 160 / basinRadius d + 160 / basinRadius c + C := by
    have hu := pole_error d (hm hz)
    rw [hl] at hu
    have hv := norm_sub_le_of_le hu (pole_error c hz)
    rw [sub_sub_sub_cancel_right] at hv
    have hb' := norm_sub_le_of_le hv (hb (F z))
    rw [sub_sub_sub_cancel_right] at hb'
    exact hb'
  have hE : IsPreconnected puncturedBall :=
    disk_minus_finite (c:=0) one_pos (finite_singleton 0)
  have heq : EqOn (P ∘ L) (G ∘ F) puncturedBall := by
    refine bounded_agreement (d:=d) (C:=160 / basinRadius d + 160 / basinRadius c + C) hE hf hh
      ((high_analytic (basin_series d)).continuousOn.comp hL.continuousOn hm)
      (G.continuous.comp_continuousOn (high_analytic (basin_series c)).continuousOn)
      ?_ eqP ?_ (fun _ hz => high_nonzero ((high_bijection d).mapsTo (hm hz)))
      (by positivity) bound
    · intro z hz
      refine (high_escapes ((high_bijection d).mapsTo (hm hz))).congr' (.of_forall fun i => ?_)
      simp only [comp_apply,hs.iterate_right i z,high_iterate (basin_series d) (hm hz)]
      rfl
    · intro z hz
      rw [comp_apply,comp_apply,eqF z hz,he]
  exact fun _ hz => heq hz

theorem ordered_escape_rigidity (he : Semiconj G (quadraticMap c) (quadraticMap d))
    (hb : ∀ z, ‖G z - z‖ ≤ C) (hc : c ∈ escapingParameters)
    (hr : basinRadius c ≤ basinRadius d) : c = d := by
  obtain ⟨hz,hz'⟩ := critical_data hc
  have hn := (basin_range d).1
  let a := (basinRadius c : ℂ) / (basinRadius d : ℂ)
  have ha : a * criticalCoord c ∈ puncturedBall := scale_pole_input hr hz
  have hh := high_transport he hb hr _ hz
  rw [hz',(critical_marks he).2] at hh
  have ht := critical_unique ha hh
  apply parameter_injective hc (escape_conjugacy he hc)
  rw [parameterCoord,parameterCoord,← ht,← mul_assoc,
    show (basinRadius d : ℂ) * a = (basinRadius c : ℂ) from
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')]

/-- A conjugacy at bounded distance from the identity determines the
escaping quadratic parameter. No differentiability or quasiconformality
of the conjugacy is required. -/
theorem escape_rigidity (he : Semiconj G (quadraticMap c) (quadraticMap d))
    (hb : ∀ z, ‖G z - z‖ ≤ C) (hc : c ∈ escapingParameters) : c = d := by
  rcases le_total (basinRadius c) (basinRadius d) with hr | hr
  · exact ordered_escape_rigidity he hb hc hr
  have hi (z) : ‖G.symm z - z‖ ≤ C := by
    rw [norm_sub_rev]
    simpa only [G.apply_symm_apply] using hb (G.symm z)
  exact (ordered_escape_rigidity (reverse_conjugacy he) hi (escape_conjugacy he hc) hr).symm

end Variation

end LeanLibrary.Tuning
