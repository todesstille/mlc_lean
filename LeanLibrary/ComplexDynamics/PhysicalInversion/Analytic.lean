module

public import LeanLibrary.ComplexDynamics.PhysicalInversion.Visits

/-! PhysicalInversion — Analytic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalInversion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

/-- A continuous inverse, open at the reference point, inherits
analyticity from the forward function. -/
theorem inverse (hf : AnalyticAt ℂ f (R x)) (ho : map R (𝓝 x) = 𝓝 (R x))
    (he : ∀ᶠ z in 𝓝 x, f (R z) = z) : AnalyticAt ℂ R x := by
  have hh : ∀ᶠ w in 𝓝 (R x), R (f w) = w := by
    rw [← ho,eventually_map]
    exact he.mono fun z hz => congrArg R hz
  have hi : LeftInvOn R f {w | R (f w) = w} := fun _ hw => hw
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hf).mp ⟨_,hh,hi.injOn⟩
  obtain ⟨G,hG⟩ := MultiplierRegularity.coordinate_of_regular hf hd
  have ha := hG.inverse
  rw [he.self_of_nhds] at ha
  apply ha.congr
  have ht : Tendsto R (𝓝 x) (𝓝 (R x)) := ho.le
  filter_upwards [ht.eventually hG.left,he] with z hz hz'
  rwa [hz'] at hz

theorem analytic_of_hit (hv : Linear ((quadraticMap c)^[j]) x a u v)
    (hl : Complex.exp L = a) (ho : map R (𝓝 y) = 𝓝 (R y))
    (he : ∀ᶠ w in 𝓝 y, Hits c j L v (R w) m w) : AnalyticAt ℂ R y := by
  have hp := log_positive hl hv.expands
  obtain ⟨r,hr⟩ := finite_test hv hl
  obtain ⟨n,hn,ha⟩ := ((retreat_more hp (R y) r).and
    ((exp_left hp (R y)).eventually hv.inverse.eventually_analyticAt)).exists
  have ht : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w-n*L)) (R y) :=
    (analyticAt_id.sub analyticAt_const).cexp
  let f := (quadraticMap c)^[m+n*j] ∘ representative L v n
  have hf : AnalyticAt ℂ f (R y) := (((differentiable_quadraticMap c).iterate _).analyticAt _).comp
    (ha.comp (f := fun w : ℂ => Complex.exp (w-n*L)) ht)
  apply inverse hf ho
  have hc : ContinuousAt (fun w => (R w-n*L).re) y :=
    continuous_re.continuousAt.comp (f := fun w => R w-n*L)
      ((show ContinuousAt R y from ho.le).sub continuousAt_const)
  filter_upwards [he,hc.eventually (gt_mem_nhds hn)] with w hw hw'
  exact (hr m n _ _ hw').mp hw

end LeanLibrary.PhysicalInversion
