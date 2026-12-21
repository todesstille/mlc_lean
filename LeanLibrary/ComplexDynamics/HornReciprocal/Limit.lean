module

public import LeanLibrary.ComplexDynamics.PhysicalFlightMarks.Result

/-! The limiting reciprocal reading and its convergence. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

def limitCoeff := coeff renorm

def time (z : ℂ) := invertAt limitCoeff z

theorem jet (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) :
    deriv (deriv f) 0 = 2 * coeff f := by
  have ha : AnalyticAt ℂ (slopeMap f) 0 := hf.dslope _
  refine product_second ha ?_
  filter_upwards [ha.eventually_analyticAt] with w hw
  refine product_derivative (f := f) (v := slopeMap f) ?_ hw
  intro z
  simpa [hz,smul_eq_mul,slopeMap] using sub_smul_dslope f 0 z

theorem regular : AnalyticAt ℂ renorm 0 :=
  (full_analytic _ (mem_ball_self one_pos)).congr (agrees (Or.inl rfl))

theorem second : deriv (deriv renorm) 0 = 2 * limitCoeff := jet renorm regular renorm_zero

theorem unit : limitCoeff ≠ 0 := by
  intro he
  exact quadratic_germ (by rw [second,he,mul_zero])

theorem tangent : slopeMap renorm 0 = 1 := by
  rw [slopeMap,dslope_same,HornContinuation.multiplier.deriv]

theorem movement :
    Tendsto (fun z => time (full z) - time z) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
  have ha : AnalyticAt ℂ (slopeMap renorm) 0 := regular.dslope _
  have hb : ContinuousAt (InfinityJet.disp renorm) 0 := by
    exact (ha.dslope 0).continuousAt.div
      (continuousAt_const.mul ha.continuousAt) (mul_ne_zero unit (by rw [tangent];norm_num))
  have hz : InfinityJet.disp renorm 0 = 1 := by
    rw [InfinityJet.disp,dslope_same,tangent,mul_one]
    exact div_self unit
  have ht := hb.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  rw [hz] at ht
  apply ht.congr'
  have hn := ha.continuousAt.eventually_ne (show slopeMap renorm 0 ≠ 0 by rw [tangent];simp)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (agrees (z := 0) (Or.inl rfl)).filter_mono nhdsWithin_le_nhds] with z hne hm he
  have h₀ : z ≠ 0 := hm
  have hi : z * slopeMap renorm z = renorm z := by
    simpa [renorm_zero,smul_eq_mul,slopeMap] using sub_smul_dslope renorm 0 z
  rw [InfinityJet.disp,dslope_of_ne _ h₀,slope_def_field,tangent,sub_zero,he,← hi]
  have h : coeff renorm ≠ 0 := unit
  unfold time invertAt limitCoeff
  field_simp
  ring

end LeanLibrary.HornReciprocal
