module

public import LeanLibrary.ComplexDynamics.Tuning.TiltedLog

/-! Sublinear winding as the logarithmic radial rate tends to zero. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster
open LeanLibrary.PeriodicLanding LeanLibrary.RepellingDisk
variable {p q : ℕ} {a : ℂ} {Z U : ℕ → ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.JuliaExpansion

variable {A : ℂ} {δ : ℝ} {Y : ℕ → ℂ}

private theorem linear_majorant {Y : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hy : ∀ᶠ n in atTop, Y n ≤ a*n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Y n ≤ C + a*n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hy
  obtain ⟨C,hC⟩ := ((Set.finite_Iic k).image Y).bddAbove
  refine ⟨|C|,abs_nonneg _,fun n => ?_⟩
  rcases le_total n k with h|h
  · exact (hC (mem_image_of_mem Y h)).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right (by positivity)))
  exact (hk n h).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- The angular rate becomes small when the radial logarithmic rate
is small. The threshold is independent of the sampling stride q. -/
theorem slow_ray (hd : 2 ≤ D) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g B : ℂ → ℂ} {c x u : ℂ} {t : ℝ} {q : ℕ},
      ExteriorChart c g → diskLog g x B → ‖u‖ = 1 → 0 < t → 0 < q →
      (∀ᶠ n : ℕ in atTop, |(raySample B D t u (q*n)).re| ≤ δ*(q*n : ℕ)) →
      ∃ C : ℝ, ∀ n : ℕ, ‖raySample B D t u n‖ ≤ C + ε*n := by
  obtain ⟨P,hP,hpack⟩ := ray_packing hd (half_pos hε)
  let δ := ε/(4*P)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2*P*δ = ε/2 := by unfold δ; field_simp; norm_num
  refine ⟨δ,hδ,?_⟩
  intro g B c x u t q h hb hu ht hq hrate
  have hsmall := ((tendsto_nhdsWithin_iff.mp (rayDepth_limit hd ht)).1.mul_const
    (2*D)).eventually_lt_const (by simp : (0:ℝ)*(2*D)<1)
  obtain ⟨k,hk⟩ := ((index_multiple hq).eventually hsmall).exists
  have ht' := rayDepth_pos hd ht (q*k)
  let L := raySample B D (rayDepth D t (q*k)) u
  have hl (n : ℕ) : L n = raySample B D t u (q*k+n) := sample_shift _ _ _ _ _ _
  obtain ⟨A,hA,hA'⟩ := linear_majorant (Y := fun n => |(raySample B D t u (q*n)).re|)
    (show 0 ≤ δ*(q:ℝ) by positivity) (hrate.mono fun n hn => by
      simpa only [Nat.cast_mul,mul_assoc] using hn)
  have hc := rayStepBound_nonneg D
  let C := A + δ*(q:ℝ)*k + q*rayStepBound D
  have hC : 0 ≤ C := by unfold C; positivity
  have hreal (i : ℕ) : |(L i).re| ≤ C + δ*i := by
    have hh := sample_bound h hb hu hd ht' hk (q*(i/q)) (i%q)
    rw [Nat.div_add_mod] at hh
    have hb' := (Complex.abs_re_le_norm _).trans (hh.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt i hq).le) hc))
    change |(L i - L (q*(i/q))).re| ≤ _ at hb'
    have hL : |(L (q*(i/q))).re| ≤ A + δ*q*(↑(k+i/q) : ℝ) := by
      rw [hl,← Nat.mul_add]
      exact hA' _
    have hi : (q:ℝ)*(↑(i/q):ℝ) ≤ i := by exact_mod_cast Nat.mul_div_le i q
    rw [sub_re] at hb'
    rw [Nat.cast_add] at hL
    unfold C
    have hδi := mul_le_mul_of_nonneg_left hi hδ.le
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hL).1,(abs_le.mp hb').1],
      by linarith [(abs_le.mp hL).2,(abs_le.mp hb').2]⟩
  have hbnd (n : ℕ) : ‖L n‖ ≤ ‖L 0‖ + P*(2*C+1) + ε*n := by
    have hh := hpack (N := 1) (n := n) h hb ht' hk
      (show 0 ≤ C+δ*n by positivity) (fun _ => u) (fun _ => hu)
      (fun a b hn => False.elim (hn (Subsingleton.elim a b)))
      (fun _ i hi => (hreal i).trans (by gcongr))
    simp only [Fin.sum_univ_one,Nat.cast_one,one_mul] at hh
    have ht₀ := norm_sub_le_norm_sub_add_norm_sub (L n) (L 0) 0
    rw [sub_zero,sub_zero] at ht₀
    change ‖L n - L 0‖ ≤ _ at hh
    linarith [congrArg (fun z : ℝ => z*n) he]
  obtain ⟨R,hR⟩ := ((Set.finite_Iic (q*k)).image (fun n => ‖raySample B D t u n‖)).bddAbove
  refine ⟨max R (‖L 0‖ + P*(2*C+1)),fun n => ?_⟩
  rcases le_total n (q*k) with h|h
  · exact (hR (mem_image_of_mem _ h)).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← hl]
  exact (hbnd j).trans (add_le_add (le_max_right _ _) (by gcongr; omega))

end LeanLibrary.Tuning
