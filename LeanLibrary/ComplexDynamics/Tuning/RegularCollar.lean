module

public import LeanLibrary.ComplexDynamics.Tuning.MovingExtension
import LeanLibrary.ComplexDynamics.NoIsolatedTips.Result

/-! A compact core strictly inside a quadratic-like extension, with a
connected exterior and a regular collar for the lifting construction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

theorem collar_core (X : Exterior S) {s : ℝ} (hs : s < 1)
    (e : Extension f g S B (tube X s) x) :
    ∃ A, S ⊆ interior A ∧ IsPreconnected Aᶜ ∧ Extension f g A B (tube X s) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  let E := {z | z ∈ Sᶜ ∧ ‖X.coord z‖ < r}
  have ho : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    exact inter_mem (X.compact.isClosed.isOpen_compl.mem_nhds hz.1)
      ((X.coordA z hz.1).continuousAt.norm.eventually (gt_mem_nhds hz.2))
  have hm : ball (0:ℂ) r \ {0} ⊆ puncturedBall := by
    intro w hw
    exact ⟨ball_subset_ball hr'.le hw.1,hw.2⟩
  have he : X.point '' (ball (0:ℂ) r \ {0}) = E := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(X.out (hm hw)).1,by rw [(X.out (hm hw)).2]; exact mem_ball_zero_iff.mp hw.1⟩
    intro hz
    exact ⟨X.coord z,⟨mem_ball_zero_iff.mpr hz.2,(X.back hz.1).1.2⟩,(X.back hz.1).2⟩
  have hconn : IsPreconnected E := by
    rw [← he]
    apply (NoIsolatedTips.punctured_disk_connected NoIsolatedTips.polar_disk).image
    exact fun z hz => (X.pointA z (hm hz)).continuousAt.continuousWithinAt
  have ha : S ⊆ interior Eᶜ :=
    (mem_tube X r).trans ((open_tube X hr').subset_interior_iff.mpr
      fun _ hz h => (hz h.1).not_gt h.2)
  have hi : Eᶜ ⊆ tube X s := fun z hz hn =>
    hr.trans_le (le_of_not_gt fun h => hz ⟨hn,h⟩)
  have hh : Eᶜᶜ ⊆ Sᶜ := compl_subset_compl.mpr (ha.trans interior_subset)
  refine ⟨Eᶜ,ha,by simpa using hconn,⟨?_,e.outer,e.domain,hi,e.contained,e.agrees,e.smooth,
    e.exit.mono_left hh,e.escape,e.analytic,fun _ hz => e.positive _ (hh hz),e.leading,e.nonzero⟩⟩
  exact e.outer.of_isClosed_subset ho.isClosed_compl (hi.trans e.contained)

structure CollarData (f g : ℂ → ℂ) (K A B U : Set ℂ) (x : ℂ) (φ : ℂ → ℂ) : Prop where
  extension : Extension f g A B U x
  connected : IsPreconnected Aᶜ
  inside : K ⊆ interior A \ tsupport φ
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U
  regular : ∀ z ∈ tsupport φ, deriv f z ≠ 0
  edge : ∀ z ∈ frontier A, ∀ᶠ y in 𝓝 z, φ y = 1

theorem regular_collar (h : QuadraticLike f D V) (hf : Differentiable ℂ f) :
    ∃ g A B U x φ, CollarData f g (staysIn f D) A B U x φ := by
  obtain ⟨g,S,B,x,X,s,hs,e,hk⟩ := tubular_extension h
  obtain ⟨A,ha,hc,e'⟩ := collar_core X hs e
  have hi : frontier A ⊆ tube X s \ S := by
    rw [e'.inner.isClosed.frontier_eq]
    exact fun z hz => ⟨e'.encloses hz.1,fun h => hz.2 (ha h)⟩
  obtain ⟨ψ,hψ,_,h₁,h₂,h₃⟩ := (e'.inner.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans e'.inner.isClosed.closure_subset)).exists_contDiff_cutoff_eventuallyEq_one
    (e.domain.sdiff e.inner.isClosed) hi
  let φ := Complex.ofReal ∘ ψ
  have ht : tsupport φ ⊆ tube X s \ S :=
    (tsupport_comp_subset Complex.ofReal_zero ψ).trans h₃
  refine ⟨g,A,B,tube X s,x,φ,e',hc,fun z hz => ⟨ha (hk hz),fun h => (ht h).2 (hk hz)⟩,
    ?_,h₂.comp_left Complex.ofReal_zero,ht.trans sdiff_subset,?_,?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (hψ.of_le (by simp))
  · intro z hz
    have hdet := e.positive z (ht hz).2
    have he := e.agrees.eventuallyEq_of_mem (e.domain.mem_nhds (ht hz).1)
    rw [← he.fderiv_eq] at hdet
    have hp := parts_lt hdet
    rw [second_zero (hf z),first,(hf z).wirtingerDeriv_eq_fderiv,
      fderiv_apply_one_eq_deriv,norm_zero] at hp
    exact norm_pos_iff.mp hp
  intro z hz
  filter_upwards [h₁ z hz] with y hy
  simp [φ,hy]

end Variation

end LeanLibrary.Tuning
