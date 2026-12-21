module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Partner
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! ParabolicParity — Grid. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicParity

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.GapParameters LeanLibrary.RayExceptions
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicParameterLanding
open LeanLibrary.SatelliteSimplicity LeanLibrary.WindowFrontier LeanLibrary.PeriodicDirections

variable {x y u v : ℂ} {w : ℂ} {n : ℕ} {l t : ℝ} {e : ℝ}


open LeanLibrary.Schleicher
variable {q k : ℕ} {c : ℂ}

open LeanLibrary.ExteriorSector LeanLibrary.WindowPullback LeanLibrary.FarAsymptotic
open LeanLibrary.OutsideGap LeanLibrary.PrimaryRayPeriod LeanLibrary.ParabolicRoots

open LeanLibrary.CharacteristicGap

theorem twins_even {J : Finset ℤ} {g : ℤ → ℂ}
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

theorem grid_eq (n : ℕ) (t : ℝ) :
    squareIter n (direction t) = direction t ↔
      ∃ k : ℤ, ((2:ℝ)^n-1)*t = k := by
  rw [← angle_power,angleAfter]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := equal_phase_period h
    exact ⟨k,by linarith⟩
  rintro ⟨k,hk⟩
  rw [show (2:ℝ)^n*t = t+k by linarith,direction_periodic]


def den (n : ℕ) := (2:ℝ)^n-1
def grid (n : ℕ) (l t : ℝ) := Finset.Ioc ⌊den n*l⌋ ⌊den n*t⌋
def pt (n : ℕ) (a : ℤ) := direction ((a:ℝ)/den n)

theorem den_pos (hn : 0 < n) : 0 < den n := sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')

theorem has (hn : 0 < n) (k : ℤ) :
    k ∈ grid n l t ↔ (k:ℝ)/den n ∈ Ioc l t := by
  rw [grid,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,mem_Ioc,
    lt_div_iff₀ (den_pos hn),div_le_iff₀ (den_pos hn),mul_comm l,mul_comm t]

theorem returns (hn : 0 < n) (k : ℤ) : squareIter n (pt n k) = pt n k :=
  (grid_eq _ _).mpr ⟨k,mul_div_cancel₀ _ (den_pos hn).ne'⟩

theorem in_range (hl : 0 ≤ l) (ht : t < 1) (hn : 0 < n) {k : ℤ}
    (hk : k ∈ grid n l t) : (k:ℝ)/den n ∈ Ico (0:ℝ) 1 :=
  ⟨hl.trans ((has hn k).mp hk).1.le,((has hn k).mp hk).2.trans_lt ht⟩

theorem injective (hl : 0 ≤ l) (ht : t < 1) (hn : 0 < n) :
    InjOn (pt n) (grid n l t : Set ℤ) := by
  intro i hi j hj he
  have hh := unit_lift_unique (in_range hl ht hn hi) (in_range hl ht hn hj) he
  exact_mod_cast (div_left_inj₀ (den_pos hn).ne').mp hh

theorem outside_even (hl : 0 ≤ l) (ht : t < 1)
    (hx : Touch c l) (hy : Touch c t) (hn : 0 < n) :
    ∀ J : Finset ℤ, (∀ a, a ∈ J ↔ a ∈ grid n l t ∧ ¬ ParameterLands (pt n a) c) →
      Even J.card := by
  intro J h
  apply twins_even ((injective hl ht hn).mono (show (J : Set ℤ) ⊆ grid n l t from
    fun a ha => ((h a).mp ha).1))
  intro a ha
  obtain ⟨h₁,h₂⟩ := (h a).mp ha
  obtain ⟨h₃,h₄⟩ := (has hn a).mp h₁
  have ht' : (a:ℝ)/den n < t := h₄.lt_of_ne (by
    rintro rfl; exact h₂ (hy.2 n hn (returns hn a)))
  obtain ⟨f,hf,he,hf',hp⟩ := partner hl ht hx hy hn ⟨h₃,ht'⟩ (returns hn a) h₂
  obtain ⟨j,hj⟩ := (grid_eq _ _).mp he
  have hh : (j:ℝ)/den n = f := (div_eq_iff (den_pos hn).ne').mpr (by rw [mul_comm];exact hj.symm)
  have he' : pt n j = direction f := by rw [pt,hh]
  refine ⟨j,(h j).mpr ⟨(has hn j).mpr ?_,by rwa [he']⟩,by rwa [he']⟩
  rw [hh];exact ⟨hf.1,hf.2.le⟩

end LeanLibrary.ParabolicParity
