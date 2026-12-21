module

public import LeanLibrary.ComplexDynamics.Tuning.ExactCount

/-! Conservation of the number of centers, including exact periods. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.Surgery LeanLibrary.ReturnLocus LeanLibrary.CenterPolynomial

variable {c d w : ℂ} {m n k N : ℕ} {α β : ℝ} {J : Set ℂ} {g : ℂ → ℂ}

/-- The cardinality on the right includes every center, with multiplicity
given by its actual straightening fiber. -/
theorem Seed.center_sum (h : Seed α β m w J) (hn : 0 < N) (S : Finset ℂ)
    (hs : (S : Set ℂ) = returnCenters N) :
    ∑ d ∈ S, (fiber α β m w d).ncard = S.card := by
  classical
  let A := returnCountSet α β m w N
  have ha : A.Finite := (center_count (Nat.mul_pos (Nat.succ_pos m) hn)).1.subset inter_subset_right
  let f := fun c => if hc : c ∈ returnLocus α β m w then
    (parameter h.wake ⟨c,hc⟩ : ℂ) else 0
  have hv (c : ℂ) (hc : c ∈ A) : StraightensTo α β m w c (f c) := by
    dsimp only [f]
    rw [dite_eq_left hc.1]
    exact parameter_spec h.wake ⟨c,hc.1⟩
  have hm : MapsTo f (↑ha.toFinset) ↑S := by
    rw [hs,ha.coe_toFinset]
    exact fun c hc => ((hv c hc).center_iff h N).mp hc.2
  have he (d : ℂ) (hd : d ∈ S) :
      fiber α β m w d = ↑(ha.toFinset.filter (fun c => f c = d)) := by
    have ht : d ∈ returnCenters N := hs ▸ (show d ∈ (S : Set ℂ) from hd)
    ext c
    simp only [Finset.mem_coe,Finset.mem_filter,Finite.mem_toFinset]
    constructor
    · intro hcd
      have hh : StraightensTo α β m w c d := hcd
      have hc : c ∈ A := ⟨hh.source h.wake,(hh.center_iff h N).mpr ht⟩
      exact ⟨hc,(hv c hc).unique h.wake hh⟩
    · rintro ⟨hc,rfl⟩
      exact hv c hc
  calc
    _ = ∑ d ∈ S, (ha.toFinset.filter (fun c => f c = d)).card := by
      exact Finset.sum_congr rfl fun d hd => by rw [he d hd,ncard_coe_finset]
    _ = ha.toFinset.card := (Finset.card_eq_sum_card_fiberwise hm).symm
    _ = S.card := by
      rw [← ncard_eq_toFinset_card A ha, ← ncard_coe_finset,hs,(center_count hn).2]
      exact marked_center_count h.wake hn

/-- Separate centers of exact period from the lower divisors. -/
def centersAt (N : ℕ) := {d : ℂ | minimalPeriod (quadraticMap d) 0 = N}

theorem exact_subset (hd : k ∣ N) : centersAt k ⊆ returnCenters N := by
  intro d he
  have hh : minimalPeriod (quadraticMap d) 0 = k := he
  exact (isPeriodicPt_iff_minimalPeriod_dvd.mpr (hh ▸ hd) :
    IsPeriodicPt (quadraticMap d) N 0).eq

theorem finite_at (hn : 0 < N) : (centersAt N).Finite :=
  (center_count hn).1.subset (exact_subset (dvd_refl _))

theorem Seed.exact_sum (h : Seed α β m w J) (hn : 0 < N) (S : Finset ℂ)
    (hs : (S : Set ℂ) = centersAt N) :
    ∑ d ∈ S, (fiber α β m w d).ncard = S.card := by
  classical
  induction N using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    let T := (center_count hn).1.toFinset
    let g (c : ℂ) := minimalPeriod (quadraticMap c) 0
    let f (c : ℂ) := (fiber α β m w c).ncard
    have ht : (T : Set ℂ) = returnCenters N := (center_count hn).1.coe_toFinset
    have hm : ∀ c ∈ T, g c ∈ N.divisors := by
      intro c hc
      have hu : c ∈ returnCenters N := ht ▸ (show c ∈ (T : Set ℂ) from hc)
      exact Nat.mem_divisors.mpr ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp
        (show IsPeriodicPt (quadraticMap c) N 0 from hu),hn.ne'⟩
    let L (n : ℕ) := T.filter (fun c => g c = n)
    have hl (n : ℕ) (hd : n ∣ N) : (L n : Set ℂ) = centersAt n := by
      ext c
      simp only [L,Finset.mem_coe,Finset.mem_filter]
      exact ⟨fun ha => ha.2,fun ha => ⟨(show c ∈ (T : Set ℂ) by
        rw [ht]; exact exact_subset hd ha),ha⟩⟩
    have hn' := Nat.mem_divisors.mpr ⟨dvd_refl N,hn.ne'⟩
    have hsum : ∑ n ∈ N.divisors, ∑ c ∈ L n, f c = ∑ n ∈ N.divisors, (L n).card :=
      (Finset.sum_fiberwise_of_maps_to hm f).trans ((h.center_sum hn T ht).trans
        (Finset.card_eq_sum_card_fiberwise (f:=g) (s:=T) (t:=N.divisors) hm))
    have he : ∑ n ∈ N.divisors.erase N, ∑ c ∈ L n, f c =
        ∑ n ∈ N.divisors.erase N, (L n).card := by
      apply Finset.sum_congr rfl
      intro n hq
      obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hq
      have hd' := (Nat.mem_divisors.mp hd).1
      exact ih n (lt_of_le_of_ne (Nat.le_of_dvd hn hd') hne)
        (Nat.pos_of_dvd_of_pos hd' hn) _ (hl n hd')
    rw [← Finset.sum_erase_add _ _ hn',← Finset.sum_erase_add _ (fun n => (L n).card) hn',
      he] at hsum
    have hsn : S = L N := Finset.coe_injective (hs.trans (hl N (dvd_refl _)).symm)
    rw [hsn]
    exact Nat.add_left_cancel hsum

end LeanLibrary.Tuning
