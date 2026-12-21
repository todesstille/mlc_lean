module

public import LeanLibrary.ComplexDynamics.EscapePaths.Logarithm

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

variable {L : ℂ → ℂ} {X : ℝ}

theorem Logarithm.segment (h : Logarithm L r) (z : ℂ) (_hz : z ∈ high r) (a : ℂ) (t : ℝ)
    (ht : z+t*a ∈ high r) :
    HasDerivAt (fun x : ℝ => L (z+x*a)) (deriv L (z+t*a) * a) t := by
  have hh : HasDerivAt (fun x : ℂ => z+x*a) a (t:ℂ) := by
    simpa using (((hasDerivAt_id' (t:ℂ)).mul_const a).const_add z)
  exact ((h.hol _ ht).differentiableAt.hasDerivAt.comp (t:ℂ) hh).comp_ofReal

theorem Logarithm.vertical (h : Logarithm L r) (hu : r+1 ≤ u.im) (hx : 0 ≤ X) :
    ‖L (u+X*I) - L u‖ ≤ 2 * Real.log (1+X) := by
  have hz (t : ℝ) (ht : 0 ≤ t) : u+t*I ∈ high r := by
    simpa [high] using (show r < u.im + t by linarith)
  have hg (t : ℝ) (ht : 0 ≤ t) :=
    (h.segment u (show r < u.im by linarith) I t (hz t ht)).sub_const (L u)
  have hB (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun x : ℝ => 2 * Real.log (1+x)) (2/(1+t)) t := by
    have hh := ((hasDerivAt_id' t).const_add 1).log (by dsimp; linarith)
    simpa only [mul_one_div] using hh.const_mul 2
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := X)
    (f := fun t : ℝ => L (u+t*I) - L u) (f' := fun t => deriv L (u+t*I) * I)
    (B := fun t => 2 * Real.log (1+t)) (B' := fun t => 2/(1+t))
    (fun t ht => (hg t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hg t ht.1).hasDerivWithinAt) (by simp)
    (fun t ht => (hB t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hB t ht.1).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hx)
  intro t ht
  have hb := h.bound _ (hz t ht.1)
  have he : (u+t*I).im = u.im+t := by simp
  rw [he] at hb
  rw [norm_mul,norm_I,mul_one,le_div_iff₀ (by linarith [ht.1] : 0 < 1+t)]
  nlinarith [norm_nonneg (deriv L (u+t*I))]

theorem Logarithm.horizontal (h : Logarithm L r) (hu : r+1+X ≤ u.im) (hx : 0 ≤ X) :
    ‖L (u+X) - L u‖ ≤ 2 := by
  have hz (t : ℝ) : u+t ∈ high r := by simp [high]; linarith
  have hc : ∀ t ∈ Icc 0 X, HasDerivWithinAt (fun t : ℝ => L (u+t))
      (deriv L (u+t)) (Icc 0 X) t := by
    intro t _
    simpa using (h.segment u (show r < u.im by linarith) 1 t
      (by simpa using hz t)).hasDerivWithinAt (s := Icc 0 X)
  have hp : 0 < 1+X := by linarith
  have hd (t : ℝ) (_ht : t ∈ Ico 0 X) : ‖deriv L (u+t)‖ ≤ 2/(1+X) := by
    have hh := h.bound _ (hz t)
    rw [add_im,ofReal_im,add_zero] at hh
    rw [le_div_iff₀ hp]
    nlinarith [norm_nonneg (deriv L (u+t))]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hc hd X (right_mem_Icc.mpr hx)
  simp only [ofReal_zero,add_zero,sub_zero] at hh
  exact hh.trans (by rw [div_mul_eq_mul_div,div_le_iff₀ hp]; linarith)

theorem Logarithm.variation (h : Logarithm L r) (hu : r+1 ≤ u.im) (hx : 0 ≤ X) :
    ‖L (u+X) - L u‖ ≤ 4 * Real.log (1+X) + 2 := by
  have h1 := h.vertical hu hx
  have h2 := h.vertical (u := u+X) (by simpa using hu) hx
  have h3 := h.horizontal (u := u+X*I) (by simpa using hu) hx
  rw [add_right_comm u _ (↑X : ℂ)] at h3
  rw [norm_sub_rev] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (L (u+X)) (L (u+X+X*I)) (L u),
    norm_sub_le_norm_sub_add_norm_sub (L (u+X+X*I)) (L (u+X*I)) (L u)]

end LeanLibrary.EscapePaths
