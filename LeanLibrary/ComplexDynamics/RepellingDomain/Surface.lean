module

public import LeanLibrary.ComplexDynamics.RepellingDomain.Ellipse

/-! A planar realization of the four glued half-sheets, including both seams. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingDomain

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- Projection from the square-root coordinate to the infinity coordinate. -/
def project (u : ℂ) : ℂ := -4/u^2

/-- Complement of the closed wedge of half-angle π/6. -/
def clear (r : ℝ) (z : ℂ) := z.re < r + Real.sqrt 3 * |z.im|

/-- The primary sheet has Re u > 0. Both sides of the imaginary axis
are present over (1/20,27), and the secondary negative-real cut is
excluded. These are the identifications defining the surface X. -/
def X := {u : ℂ | u ≠ 0 ∧ 1/20 < ‖project u‖ ∧ clear 27 (project u) ∧
   (0 < u.re ∨ (u.im ≠ 0 ∧ ‖project u‖ < 266))}

theorem project_norm (u : ℂ) : ‖project u‖ = 4/‖u‖^2 := by
  rw [project,norm_div,norm_neg,norm_ofNat,norm_pow]

theorem project_analytic (hu : u ≠ 0) : AnalyticAt ℂ project u :=
  analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hu)

theorem imaginary (hu : u.re = 0) : project u = ↑(4/u.im^2:ℝ) := by
  have he : u = (u.im:ℂ)*I := by apply Complex.ext <;> simp [hu]
  calc
    project u = project ((u.im:ℂ)*I) := congrArg project he
    _ = _ := by unfold project;rw [mul_pow,I_sq];push_cast;ring

theorem on_base : X ⊆ base := by
  intro u hu
  obtain ⟨_,_,hc,h⟩ := hu
  rcases h with h|⟨hi,_⟩
  · exact Or.inl h
  refine Or.inr ⟨hi,or_iff_not_imp_left.mpr fun hn => ?_⟩
  unfold clear at hc
  rw [imaginary (not_not.mp hn),ofReal_re,ofReal_im,abs_zero,mul_zero,add_zero] at hc
  linarith [(div_lt_iff₀ (sq_pos_of_ne_zero hi)).mp hc]

theorem open_X : IsOpen X := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hn,hs,hc,he⟩
  have ht := (project_analytic hn).continuousAt
  have hr := continuous_re.continuousAt.comp ht
  have hi := continuous_im.continuousAt.comp ht
  have hg : ∀ᶠ w in 𝓝 u, clear 27 (project w) :=
    hr.eventually_lt (continuousAt_const.add (continuousAt_const.mul hi.abs)) hc
  have hh : ∀ᶠ w in 𝓝 u, 0 < w.re ∨ (w.im ≠ 0 ∧ ‖project w‖ < 266) := by
    rcases he with he|⟨hy,hz⟩
    · exact (continuous_re.continuousAt.eventually (lt_mem_nhds he)).mono fun _ hv => Or.inl hv
    · filter_upwards [continuous_im.continuousAt.eventually_ne hy,
        ht.norm.eventually (gt_mem_nhds hz)] with w hw hm
      exact Or.inr ⟨hw,hm⟩
  exact (eventually_ne_nhds hn).and
    ((ht.norm.eventually (lt_mem_nhds hs)).and (hg.and hh))

end LeanLibrary.RepellingDomain
