module

public import LeanLibrary.ComplexDynamics.BranchTransport.Regular

/-! Lifting motion through a simple critical point while preserving the choice of branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BranchTransport

open LeanLibrary.AnalyticMotion
open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- Division by the unperturbed displacement is evaluated analytically at its zero. -/
def bend (f u v : ℂ → ℂ) (c : ℂ) (F : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  v (u z * Complex.sqrt (dslope (F n) (f c) (f z)))

theorem Fold.at_vertex (b : Fold f c u v) (ha : AnalyticAt ℂ f c)
    (h : Moves F id (f c)) (hc : ∀ᶠ n in atTop, F n (f c) = f c) :
    Moves (bend f u v c F) id c ∧
      ∀ᶠ p in along c, f (bend f u v c F p.1 p.2) = F p.1 (f p.2) := by
  have ds : dslope (id : ℂ → ℂ) (f c) = fun _ => 1 := by
    ext1 z
    by_cases hz : z = f c
    · simp [hz]
    rw [dslope_of_ne _ hz,slope_def_field]
    exact div_self (sub_ne_zero.mpr hz)
  have hd := h.divided
  rw [ds] at hd
  have hs : AnalyticAt ℂ Complex.sqrt 1 :=
    differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ one_mem_slitPlane
  have hh := (stationary b.analytic).mul
    ((stationary hs).comp (f := fun _ => 1) (hd.comp (stationary ha)))
  let P (n : ℕ) (z : ℂ) := u z * Complex.sqrt (dslope (F n) (f c) (f z))
  have hp : Moves P u c := hh.source (Eventually.of_forall fun _ => by simp)
  have hv := b.inverse
  rw [← b.center] at hv
  have hm : Moves (bend f u v c F) id c :=
    ((stationary hv).comp hp).source (b.left.mono fun _ hz => hz.symm)
  refine ⟨hm,?_⟩
  have hr := b.right
  rw [← b.center] at hr
  filter_upwards [point_limit.eventually b.equation,
    Tendsto.eventually hm.limit b.equation,Tendsto.eventually hp.limit hr,
    index_limit.eventually hc] with p hz ht hu hfix
  change u (bend f u v c F p.1 p.2) = u p.2 * _ at hu
  rw [hu,mul_pow,Complex.sq_sqrt,← hz,← smul_eq_mul,sub_smul_dslope,hfix] at ht
  exact sub_left_inj.mp ht

end LeanLibrary.BranchTransport
