module

public import LeanLibrary.ComplexDynamics.Schleicher.GridTwins

/-! Kneading symbols are invariant under inseparability by periodic pairs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root
open LeanLibrary.PeriodicParameterLanding LeanLibrary.Tuning.CriticalRay
open LeanLibrary.ExteriorSector LeanLibrary.WindowPullback LeanLibrary.FarAsymptotic
open LeanLibrary.OutsideGap

variable {x y u v : ℂ} {n : ℕ} {l t : ℝ}

private theorem twins_even {J : Finset ℤ} {g : ℤ → ℂ}
    (hi : InjOn g (J : Set ℤ)) (ht : ∀ a ∈ J, ∃ b ∈ J, Twins (g a) (g b)) :
    Even J.card := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rw [Nat.even_iff]
    by_cases h : J.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb,hp⟩ := ht a ha
      have hn : b ≠ a := fun e => hp.1 (congrArg g e.symm)
      have hb' := Finset.mem_erase.mpr ⟨hn,hb⟩
      have hs := Finset.erase_ssubset (s := J.erase a) hb'
      have hs' := Finset.erase_ssubset ha
      have hh := ih _ (lt_trans hs hs') (hi.mono (show (↑((J.erase a).erase b) : Set ℤ) ⊆ J
        from fun _ hz => hs'.1 (hs.1 hz))) (by
        intro c hc
        obtain ⟨hcb,hca,hc'⟩ : c ≠ b ∧ c ≠ a ∧ c ∈ J := by simpa only [Finset.mem_erase] using hc
        obtain ⟨d,hd,hd'⟩ := ht _ hc'
        refine ⟨d,Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,hd⟩⟩,hd'⟩
        · rintro rfl
          exact hca (hi hc' ha (hd'.flip.unique hp.flip))
        rintro rfl
        exact hcb (hi hc' hb (hd'.flip.unique hp)))
      have hp' := Finset.card_pos.mpr (show (J.erase a).Nonempty from ⟨b,hb'⟩)
      rw [Nat.even_iff,Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha] at hh
      rw [Finset.card_erase_of_mem ha] at hp'
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

private theorem grid_eq (n : ℕ) (t : ℝ) :
    squareIter n (direction t) = direction t ↔
      ∃ k : ℤ, ((2:ℝ)^n-1)*t = k := by
  rw [← angle_power,angleAfter]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := equal_phase_period h
    exact ⟨k,by linarith⟩
  rintro ⟨k,hk⟩
  rw [show (2:ℝ)^n*t = t+k by linarith,direction_periodic]

theorem grid_parity (hl : 0 < l) (ht : t < 1) (hlt : l ≤ t)
    (hx : x ∈ impression (direction l)) (hy : y ∈ impression (direction t))
    (hX : ∀ R : Root, x ≠ R.point) (hY : ∀ R : Root, y ≠ R.point)
    (ha : ∀ k : ℕ, 0 < k → squareIter k (direction l) ≠ direction l)
    (hb : ∀ k : ℕ, 0 < k → squareIter k (direction t) ≠ direction t)
    (hf : y ∈ periodicFiber x) (hn : 0 < n) :
    Even (⌊((2:ℝ)^n-1)*t⌋ - ⌊((2:ℝ)^n-1)*l⌋) := by
  let D := (2:ℝ)^n-1
  have hd : 0 < D := sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')
  let J := Finset.Ioc ⌊D*l⌋ ⌊D*t⌋
  have hJ (k : ℤ) : k ∈ J ↔ (k:ℝ)/D ∈ Ioo l t := by
    have he : D*t ≠ k := fun he => hb n hn ((grid_eq n t).mpr ⟨k,he⟩)
    unfold J
    rw [Finset.mem_Ioc,Int.floor_lt,Int.le_floor,mem_Ioo,
      lt_div_iff₀ hd,div_lt_iff₀ hd,mul_comm l,mul_comm t,lt_iff_le_and_ne]
    grind
  have hu {k : ℤ} (hk : k ∈ J) : (k:ℝ)/D ∈ Ico (0:ℝ) 1 :=
    ⟨(hl.trans ((hJ k).mp hk).1).le,((hJ k).mp hk).2.trans ht⟩
  have hh : Even J.card := by
    apply twins_even (g := fun k => direction ((k:ℝ)/D))
    · intro a ha b hb he
      have he' := (div_left_inj₀ hd.ne').mp (unit_lift_unique (hu ha) (hu hb) he)
      exact_mod_cast he'
    intro k hk
    have hp := (grid_eq _ _).mpr (show ∃ a : ℤ, D*((k:ℝ)/D) = a from
      ⟨k,mul_div_cancel₀ _ hd.ne'⟩)
    obtain ⟨f,hf',he,hp'⟩ := grid_twin hl ht hx hy hX hY ha hb hf hn ((hJ k).mp hk) hp
    obtain ⟨j,hj⟩ := (grid_eq _ _).mp he
    have he' : (j:ℝ)/D = f := (div_eq_iff hd.ne').mpr (by rw [mul_comm]; exact hj.symm)
    exact ⟨j,(hJ j).mpr (he'.symm ▸ hf'),by rw [he']; exact hp'⟩
  have hh' : Even (J.card:ℤ) := by exact_mod_cast hh
  dsimp only [J] at hh'
  rw [Int.card_Ioc,Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_left hlt hd.le)))] at hh'
  exact hh'

/-- The two symbols differ by sign. Using the first one as reference
eliminates the choice of a lift of the angle. -/
def kneading (u : ℂ) (i : ℕ) : ℂ :=
  angularRoot u (squareIter i u) / angularRoot u u

private theorem angular_code (t : ℝ) (i : ℕ)
    (h : squareIter (i+1) (direction t) ≠ direction t) :
    angularRoot (direction t) (squareIter i (direction t)) * direction (t/2) =
      -I * direction (-((⌊((2:ℝ)^(i+1)-1)*t⌋:ℝ)+1)/2) := by
  let k := ⌊((2:ℝ)^(i+1)-1)*t⌋
  let s := angleAfter (i+1) t - ((k:ℝ)+1)
  have he : squareIter i (direction t) ^ 2 = direction s := by
    rw [← square_succ,← angle_power]
    simpa [s,sub_eq_add_neg] using (direction_periodic (angleAfter (i+1) t) (-(k+1))).symm
  have hh : (k:ℝ) < ((2:ℝ)^(i+1)-1)*t := (Int.floor_le _).lt_of_ne
    (fun e => h ((grid_eq _ _).mpr ⟨k,e.symm⟩))
  have hl : s < t := by
    have h' : ((2:ℝ)^(i+1)-1)*t < (k:ℝ)+1 := Int.lt_floor_add_one _
    unfold s angleAfter
    linarith
  have hr : t < s+1 := by unfold s angleAfter; linarith
  have hu : ‖squareIter i (direction t)‖ = 1 := by simp [squareIter,norm_pow,direction_norm]
  have hw := lifted_root hu he hl hr
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero :
    ‖squareIter i (direction t)‖ ≠ 0))
  rw [← mul_assoc,hw,mul_assoc,← angle_product,← angle_power,mul_left_comm (direction _),
    ← angle_product]
  change -I * direction ((s-t)/2+t/2) = -I * direction (angleAfter i t + -((k:ℝ)+1)/2)
  rw [show (s-t)/2+t/2 = angleAfter i t + -((k:ℝ)+1)/2 by unfold s; rw [angle_next]; ring]

private theorem kneading_ordered (hl : 0 < l) (ht : t < 1) (hlt : l ≤ t)
    (hx : x ∈ impression (direction l)) (hy : y ∈ impression (direction t))
    (hX : ∀ R : Root, x ≠ R.point) (hY : ∀ R : Root, y ≠ R.point)
    (ha : ∀ k : ℕ, 0 < k → squareIter k (direction l) ≠ direction l)
    (hb : ∀ k : ℕ, 0 < k → squareIter k (direction t) ≠ direction t)
    (hf : y ∈ periodicFiber x) : kneading (direction l) = kneading (direction t) := by
  have he (i : ℕ) :
      angularRoot (direction l) (squareIter i (direction l)) * direction (l/2) =
      angularRoot (direction t) (squareIter i (direction t)) * direction (t/2) := by
    rw [angular_code l i (ha _ (by omega)),angular_code t i (hb _ (by omega))]
    obtain ⟨j,hj⟩ := grid_parity hl ht hlt hx hy hX hY ha hb hf (Nat.succ_pos i)
    let D := (2:ℝ)^(i+1)-1
    have h : (⌊D*t⌋:ℝ)-(⌊D*l⌋:ℝ) = (j:ℝ)+j := by
      change ⌊D*t⌋ - ⌊D*l⌋ = j+j at hj
      exact_mod_cast hj
    change -I * direction (-((⌊D*l⌋:ℝ)+1)/2) = -I * direction (-((⌊D*t⌋:ℝ)+1)/2)
    rw [show -((⌊D*l⌋:ℝ)+1)/2 = -((⌊D*t⌋:ℝ)+1)/2+j by linarith,direction_periodic]
  have he' := he 0
  simp only [squareIter,pow_zero,pow_one] at he'
  funext i
  unfold kneading
  rw [← mul_div_mul_right _ _ (show direction (l/2) ≠ 0 from norm_ne_zero_iff.mp
        (by rw [direction_norm]; exact one_ne_zero)),he i,he',
    mul_div_mul_right _ _ (show direction (t/2) ≠ 0 from norm_ne_zero_iff.mp
        (by rw [direction_norm]; exact one_ne_zero))]

theorem kneading_invariant (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x ∈ impression u) (hy : y ∈ impression v)
    (hX : ∀ R : Root, x ≠ R.point) (hY : ∀ R : Root, y ≠ R.point)
    (ha : ∀ k : ℕ, 0 < k → squareIter k u ≠ u)
    (hb : ∀ k : ℕ, 0 < k → squareIter k v ≠ v)
    (hf : y ∈ periodicFiber x) : kneading u = kneading v := by
  obtain ⟨l,hl,rfl⟩ := normalized_direction hu
  obtain ⟨t,ht,rfl⟩ := normalized_direction hv
  have hl' : 0 < l := hl.1.lt_of_ne (by rintro rfl; apply ha 1 one_pos; simp [squareIter,direction])
  have ht' : 0 < t := ht.1.lt_of_ne (by rintro rfl; apply hb 1 one_pos; simp [squareIter,direction])
  rcases le_total l t with he|he
  · exact kneading_ordered hl' ht.2 he hx hy hX hY ha hb hf
  exact (kneading_ordered ht' hl.2 he hy hx hY hX hb ha
    (periodic_same_side (impression_member hu hx) hf)).symm

theorem landing_kneading (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ParameterLands u x) (hy : ParameterLands v y)
    (hX : ∀ R : Root, x ≠ R.point) (hY : ∀ R : Root, y ≠ R.point)
    (hf : y ∈ periodicFiber x) : kneading u = kneading v := by
  have aux {a b : ℂ} (ha : ‖a‖ = 1) (hl : ParameterLands a b)
      (hb : ∀ R : Root, b ≠ R.point) (k : ℕ) (hk : 0 < k) (h : squareIter k a = a) : False := by
    obtain ⟨p,_,D,hD,_⟩ := (PeriodicParameterLanding.landing_parabolic hk ⟨ha,h⟩ hl).2.2
    exact hb ⟨b,p,hD.2.2⟩ rfl
  exact kneading_invariant hu hv (landing_in_impression hu hx) (landing_in_impression hv hy)
    hX hY (aux hu hx hX) (aux hv hy hY) hf

end LeanLibrary.Schleicher
