module

public import LeanLibrary.ComplexDynamics.EscapePaths.Opposite

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

theorem basin_uniform (hs : IsCompact S) (hm : S ⊆ basin) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, dist (Q^[n] z) (1/2) < ε := by
  refine hs.induction_on (p := fun U => ∀ᶠ n : ℕ in atTop, ∀ z ∈ U, dist (Q^[n] z) (1/2) < ε)
    (Eventually.of_forall (by simp)) (fun _ _ h ht => ht.mono fun _ hn _ hz => hn _ (h hz))
    (fun _ _ h g => (h.and g).mono fun _ hn z hz =>
      hz.elim (hn.1 z) (hn.2 z)) ?_
  intro z hz
  obtain ⟨n,hn⟩ := ((goes_right (hm hz)).eventually
    (eventually_gt_atTop (max 1 ε⁻¹))).exists
  have hc : ContinuousAt (fun z => (recPos z n).re) z :=
    continuous_re.continuousAt.comp ((IncomingCompactness.continuous_centered n).continuousAt.inv₀
      (IncomingCompactness.avoids (hm hz) n)).neg
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Ioi_mem_nhds hn)),?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  intro w hw
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (show max 1 ε⁻¹ < (recPos w n).re from hw)
  have hh := march h1 (m-n)
  rw [Nat.sub_add_cancel hm] at hh
  have h : ε⁻¹ < ‖recPos w m‖ := lt_of_lt_of_le (by linarith : ε⁻¹ < (recPos w m).re)
    (re_le_norm _)
  rw [recPos,norm_neg,norm_inv] at h
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h' => not_le.mpr h
    (by simpa only [centered,one_div] using one_div_le_one_div_of_le he h')

def strip (a H : ℝ) : Set ℂ := {z | a < z.re ∧ -H < z.im ∧ z.im < -1/2}

theorem strip_open (a H : ℝ) : IsOpen (strip a H) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

theorem strip_convex (a H : ℝ) : Convex ℝ (strip a H) :=
  (convex_halfSpace_gt Complex.reLm.isLinear _).inter
    ((convex_halfSpace_gt Complex.imLm.isLinear _).inter
      (convex_halfSpace_lt Complex.imLm.isLinear _))

theorem strip_down (a H : ℝ) : strip a H ⊆ down :=
  fun _ hz => hz.2.2.trans (by norm_num)

theorem signed_limit (hg : ContinuousOn g down) (hm : MapsTo g down basin)
    (hs : ∀ z ∈ down, g (z+1) = -Q (g z)) (H : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, ∀ z ∈ strip a H, dist (g z) (-(1/2)) < ε := by
  let S := {z : ℂ | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (-H) (-1/2)}
  have hS : IsCompact S := by
    have hc : IsClosed S := (isClosed_Icc.preimage continuous_re).inter
      (isClosed_Icc.preimage continuous_im)
    refine (isCompact_closedBall (0:ℂ) (1 + |H|)).of_isClosed_subset hc ?_
    rintro z ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_le_abs_re_add_abs_im _).trans (by
      rw [abs_of_nonneg h1,abs_of_nonpos (by linarith : z.im ≤ 0)]
      linarith [le_abs_self H])
  have hd : S ⊆ down := fun _ hz => lt_of_le_of_lt hz.2.2 (by norm_num)
  let f (z : ℂ) := -g z
  have hf : ContinuousOn f S := (hg.mono hd).neg
  have hb : f '' S ⊆ basin := by
    rintro _ ⟨z,hz,rfl⟩
    apply (basin_invariant _).mp
    rw [show Q (f z) = Q (g z) by simp [quadraticMap,f]]
    exact (basin_invariant _).mpr (hm (hd hz))
  have hi (n : ℕ) (z : ℂ) (hz : z ∈ down) : Q^[n] (f z) = f (z+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,Nat.cast_succ,← add_assoc]
      have h' : z + n ∈ down := by simpa [down] using hz
      simp [f,hs _ h',quadraticMap]
  obtain ⟨n,hn⟩ := eventually_atTop.mp (basin_uniform (hS.image_of_continuousOn hf) hb he)
  refine ⟨n,fun z hz => ?_⟩
  let m := ⌊z.re⌋₊
  have hle : n ≤ m := Nat.le_floor hz.1.le
  have hu : z - m ∈ S := by
    simp only [S,mem_ofPred,mem_Icc,sub_re,sub_im,natCast_re,natCast_im,sub_zero]
    have h := Nat.floor_le (show 0 ≤ z.re from (Nat.cast_nonneg n).trans hz.1.le)
    exact ⟨⟨sub_nonneg.mpr h,by unfold m; linarith [Nat.lt_floor_add_one z.re]⟩,
      hz.2.1.le,hz.2.2.le⟩
  have hw := hn m hle _ (mem_image_of_mem f hu)
  rw [hi m _ (hd hu),sub_add_cancel] at hw
  rw [← dist_neg_neg,neg_neg]
  exact hw

end LeanLibrary.EscapePaths
