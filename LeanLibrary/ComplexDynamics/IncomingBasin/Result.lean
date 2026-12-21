module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Basin

/-! IncomingBasin — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingBasin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

theorem shifted (hs : incoming w s) : incoming (quadraticMap (1/4) w) (s+1) := by
  have hh : Tendsto (fun n => (RealPassage.entry n:ℂ)) atTop (𝓝 0) := by
    simpa [comp_def] using (continuous_ofReal.continuousAt.tendsto.comp entry_zero)
  have he := ((hs : Tendsto _ _ _).comp (tendsto_add_atTop_nat 1)).mul
    ((hh.const_add 1).pow 2)
  rw [add_zero,one_pow,mul_one] at he
  refine (he.add_const 1).congr fun n => ?_
  have h₀ : RealPassage.entry (n+1) =
      RealPassage.entry n*(1+RealPassage.entry n) := by
    simp [RealPassage.entry,iterate_succ_apply',RealPassage.advance]
    ring
  have hp := ofReal_ne_zero.mpr (entry_estimate (n+1)).2.ne
  rw [h₀,ofReal_mul,ofReal_add,ofReal_one] at hp
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
  change displacement w (n+1) * (1+(RealPassage.entry n:ℂ))^2 + 1 = _
  rw [displacement,displacement,iterate_succ_apply,h₀,ofReal_mul,ofReal_add,ofReal_one]
  field_simp
  ring

theorem repeated_shift (hs : incoming w s) (k : ℕ) :
    incoming ((quadraticMap (1/4))^[k] w) (s+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iterate_succ_apply',Nat.cast_succ,← add_assoc]
    exact shifted ih

/-- A nonzero second limiting potential certifies escape, uniformly along
every convergent choice of phases. -/
theorem second_escape (hu : Tendsto u atTop (𝓝 t)) (hs : incoming (trace t) s)
    (hp : 0 < green (t+s)) :
    ∀ᶠ n in atTop, sample u n ∉ mandelbrotSet := by
  filter_upwards [(second_scale hu hs).eventually (lt_mem_nhds (half_pos hp))] with n hn
  intro hm
  rw [(height_membership _).mpr hm,mul_zero] at hn
  exact lt_irrefl _ hn

theorem second_obstruction (hu : Tendsto u atTop (𝓝 t)) (ht : trace t ∈ basin)
    (hh : Tendsto (fun n => 4^n * parameterHeight (sample u n)) atTop (𝓝 0)) :
    ∃ s, incoming (trace t) s ∧ trace (t+s) ∈ (quadraticPoly (1/4)).filledJuliaSet ∧
      (t+s).im ≠ -Real.pi := by
  obtain ⟨s,hs,_⟩ := available ht
  have hz : green (t+s) = 0 := by linarith [tendsto_nhds_unique (second_scale hu hs) hh]
  refine ⟨s,hs,?_,fun he => (positive_line he).ne' hz⟩
  rw [← at_cusp]
  exact potential_zero.mp hz

end LeanLibrary.IncomingBasin
