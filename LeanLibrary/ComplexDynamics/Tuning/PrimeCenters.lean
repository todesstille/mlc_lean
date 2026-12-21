module

public import LeanLibrary.ComplexDynamics.Tuning.SmallPrimitive

/-! Primitive centers at prime periods and the first nonsatellite target. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization LeanLibrary.ParabolicRoots
open LeanLibrary.CenterPolynomial LeanLibrary.CenterRootBijection LeanLibrary.ParameterFibers
open LeanLibrary.CardioidPortrait

variable {d z u : ℂ} {n k : ℕ} {K : Set ℂ}

theorem nonprimitive_prime_root (hp : n.Prime) (hd : d ∈ returnCenters n)
    (ht : ¬ primitiveAt n d) :
    rootOfCenter d ∈ cardioidParam '' {u : ℂ | u^n = 1} := by
  obtain ⟨r,_,h⟩ := root_exists_for_center hp.pos hd (fun _ => center_locus)
  rw [chosen_center_root h (fun _ h' => same_center_root h' h)]
  obtain ⟨k,K,hk,hi,hr⟩ := h
  have hd' : k ∣ n := hk ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp
    (show IsPeriodicPt (quadraticMap d) n 0 from hd)
  rcases hp.eq_one_or_self_of_dvd _ hd' with h1|h1
  · subst h1
    exact ⟨1,one_pow _,at_cusp.trans (one_cusp hr.2.2).symm⟩
  rw [h1] at hk hr
  have hs : IsSatellite n K := by
    by_contra hn
    exact ht ⟨hk,K,hr.1,hi,hn⟩
  obtain ⟨a,b,z,ha,hb,he,hz,hv⟩ := hr.2.2
  have h2 := (satellite_criterion hr ha hb he hz hv).mp hs
  have hb' : b = n := (hp.eq_one_or_self_of_dvd _ (show b ∣ n from ⟨a,he.trans (mul_comm a b)⟩)).resolve_left
    (ne_of_gt h2)
  subst b
  have ha' : a = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (he.symm.trans (one_mul n).symm)
  subst ha'
  refine ⟨_,hv.pow_eq_one,?_⟩
  have hf := minimalPeriod_eq_one_iff_isFixedPt.mp hz
  change z^2 + r = z at hf
  unfold cardioidParam value
  rw [iterate_one,deriv_quadraticMap]
  linear_combination -hf

theorem primitive_lower_bound (hp : n.Prime) :
    2^(n-1)-n ≤ {d | primitiveAt n d}.ncard := by
  classical
  let S := {d | primitiveAt n d}
  let T := returnCenters n
  let R := {u : ℂ | u^n = 1}
  have ht := (center_count hp.pos).1
  have hs : S ⊆ T := fun _ h => exact_subset (dvd_refl n) h.1
  have hr : R = ↑(Polynomial.nthRootsFinset n (1:ℂ)) :=
    Set.ext fun _ => (Polynomial.mem_nthRootsFinset hp.pos _).symm
  have hrf : R.Finite := hr.symm ▸ (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet
  have hrc : R.ncard ≤ n := by
    rw [hr,ncard_coe_finset,Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have he : rootOfCenter '' (T \ S) ⊆ cardioidParam '' R := by
    rintro _ ⟨d,hd,rfl⟩
    exact nonprimitive_prime_root hp hd.1 hd.2
  have hi := root_bijection (n:=n)
    (fun _ hd => root_exists_for_center hp.pos hd (fun _ => center_locus))
    (fun _ hr => center_of_root hr)
    (fun _ _ h => chosen_center_root h (fun _ hs => same_center_root hs h))
    (fun _ _ _ => same_root_center)
  have hf := Set.ncard_le_ncard he (hrf.image _)
  rw [(hi.injOn.mono (show T \ S ⊆ T from sdiff_subset)).ncard_image] at hf
  have hb := hf.trans ((Set.ncard_image_le hrf).trans hrc)
  have hh := Set.ncard_sdiff_add_ncard_of_subset hs ht
  have hx : T.ncard = 2^(n-1) := (center_count hp.pos).2
  change 2^(n-1)-n ≤ S.ncard
  omega

theorem primitive_three : ∃! d, primitiveAt 3 d := by
  have hl := primitive_lower_bound (show Nat.Prime 3 by decide)
  have hu : 0 < {d | primitiveAt 3 d}.ncard := lt_of_lt_of_le (by decide) hl
  obtain ⟨d,hd⟩ := Set.nonempty_of_ncard_ne_zero hu.ne'
  exact ⟨d,hd,fun _ he => primitive_small le_rfl (by decide : 0 < 3) he hd⟩

end LeanLibrary.Tuning
