module

public import LeanLibrary.ComplexDynamics.PetalReading.Persist

/-! PetalReading — Limits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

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

theorem start_inj (hZ : Reference Qzero Z) : InjOn (start Z) target := by
  intro x hx y hy h
  exact hZ.injective hx hy (mul_left_cancel₀ (scale_ne 0)
    (add_right_cancel (show LeanLibrary.LiftedFamily.scale 0 * Z x + turn 0/2 =
      LeanLibrary.LiftedFamily.scale 0 * Z y + turn 0/2 from h)))

variable (b : Run d p l C δ P Q)
include b

theorem Run.points (hZ : Reference Qzero Z) (hz : 1 < z.re) :
    Joint (fun i => row (d i) (P i) (p i)) z (start Z z) := by
  have ha := b.turn_one.comp (index_limit (x := z))
  have hg := interior_limit (b.samples hZ) hz
  have he := (((ha.pow 2).const_mul (27/16)).mul hg).add (ha.div_const 2)
  rw [one_pow,mul_one] at he
  rw [start,affine_zero]
  exact he

theorem Run.moves (hZ : Reference Qzero Z) (hz : 1 < z.re) :
    Moves (fun i => row (d i) (P i) (p i)) (start Z) z := by
  have h : ∀ᶠ x in 𝓝 z, 1 < x.re := continuous_re.continuousAt.eventually (lt_mem_nhds hz)
  have hc : ∀ᶠ x in 𝓝 z, x.re < z.re+1 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(analyticAt_const.fun_mul (hZ.analytic _ hz.le)).fun_add analyticAt_const,
    ?_,h.mono fun _ hy => b.points hZ hy⟩
  filter_upwards [point_limit.eventually (h.and hc),index_limit.eventually (b.data.and b.member),
    index_limit.eventually (b.large_real.eventually (eventually_gt_atTop (z.re+1+C)))]
      with q hq h₁ h₂
  exact h₁.1.sheet.horizontal _ _ ⟨h₁.2,hq.1,by
    change z.re+1+C < (d q.1:ℝ) at h₂; linarith [hq.2]⟩

theorem Run.advance (z : ℂ) (m : ℕ) :
    Joint (fun i => advance (d i) m (p i)) z ((quadraticMap (1/4))^[m] z) := by
  induction m with
  | zero => exact point_limit
  | succ m ih =>
    rw [iterate_succ_apply',quadraticMap]
    have hl := (ih.pow 2).add (b.param_limit.comp (index_limit (x := z)))
    apply hl.congr
    intro q
    simp only [LeanLibrary.RootPetal.advance,iterate_succ_apply',quadraticMap,comp_apply]

end LeanLibrary.PetalReading
