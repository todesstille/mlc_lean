module

public import LeanLibrary.ComplexDynamics.RegularPullbacks.Branches

/-! RegularPullbacks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularPullbacks

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

theorem differentiate (h : Branch c U Y m B) (ho : IsOpen U) (hz : z ∈ U) :
    deriv Y z = deriv ((quadraticMap c)^[m]) (B z) * deriv B z := by
  have he : Y =ᶠ[𝓝 z] ((quadraticMap c)^[m] ∘ B) :=
    (ho.eventually_mem hz).mono fun _ hw => (h.equation _ hw).symm
  exact he.deriv_eq.trans ((((differentiable_quadraticMap c).iterate m).differentiableAt.hasDerivAt.comp
    z (h.analytic z hz).differentiableAt.hasDerivAt).deriv)

theorem Branch.regular (h : Branch c U Y m B) (g : Target c U Y) (hz : z ∈ U) :
    deriv ((quadraticMap c)^[m]) (B z) ≠ 0 := by
  have hg := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (g.analytic z hz)).mp
    ⟨_,g.domain.mem_nhds hz,g.injective⟩
  rw [differentiate h g.domain hz] at hg
  exact left_ne_zero_of_mul hg

theorem Branch.unique (h : Branch c U Y m B) (h' : Branch c U Y m D) (g : Target c U Y)
    (hz : z ∈ U) (he : B z = D z) : EqOn B D U := by
  have hs : IsPreconnected U := g.simple.isPathConnected.isConnected.isPreconnected
  apply h.analytic.eqOn_of_preconnected_of_eventuallyEq h'.analytic hs hz
  obtain ⟨W,hw,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (((differentiable_quadraticMap c).iterate m).analyticAt (B z))).mpr (h.regular g hz)
  have hc := (h'.analytic z hz).continuousAt.tendsto
  rw [← he] at hc
  filter_upwards [g.domain.eventually_mem hz,(h.analytic z hz).continuousAt.eventually
    (eventually_mem_set.mpr hw),hc.eventually (eventually_mem_set.mpr hw)] with w hw' hb hd
  exact hi hb hd ((h.equation w hw').trans (h'.equation w hw').symm)

/-- Pointing successive pullbacks at compatible points forces
compatibility everywhere on the given domain. -/
theorem compatible (g : Target c U Y) (h : Branch c U Y m B) (h' : Branch c U Y (m+n) D)
    (hz : z ∈ U) (he : (quadraticMap c)^[n] (D z) = B z) :
    ∀ w ∈ U, (quadraticMap c)^[n] (D w) = B w :=
  fun _ hw => h'.shorter.unique h g hz he hw

end LeanLibrary.RegularPullbacks
