module

public import LeanLibrary.ComplexDynamics.PreprintInputs.Result

/-! Part II §6, terminal guarantees, including equality at the threshold. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalGuarantees

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.UniformCopyRate LeanLibrary.FiniteLimbScale LeanLibrary.DropCover
variable {d n i j : ℕ} {Q C T κ K B ρ L α : ℝ} {A : System} {P : Plane}

open LeanLibrary.PreprintInputs
open LeanLibrary.TruncatedMarks LeanLibrary.LevelDebits
variable {m l h r : ℕ} {u t y : ℕ → ℝ} {D v : ℝ}
open LeanLibrary.TransferLoss

/-- Half-open indexing: the last eligible position is h-1. -/
def value (t : ℕ → ℝ) (m l : ℕ) (v : ℝ) := (∑ j ∈ Finset.Ico m l, t j) + v

def legal (u t : ℕ → ℝ) (T : ℝ) (m h l : ℕ) (v : ℝ) :=
  m ≤ l ∧ l < h ∧ 0 ≤ v ∧ v ≤ t l ∧ T+v ≤ u l

structure Best (u t : ℕ → ℝ) (T : ℝ) (m h : ℕ) (Z : ℝ) : Prop where
  nonneg : 0 ≤ Z
  bound : ∀ l v, legal u t T m h l v → value t m l v ≤ Z
  attained : 0 < Z → ∃ l v, legal u t T m h l v ∧ value t m l v = Z

/-- At equality T = u l the terminal entry can vanish, but all preceding
entries must still be full. -/
theorem best (hn : ∀ i, 0 ≤ y i) (he : ∀ i, y i = min (t i) (max 0 (u i-T)))
    (hs : ∀ j l, m ≤ j → j < l → l < h → T ≤ u l → y j = t j) :
    Best u t T m h (∑ j ∈ Finset.Ico m h, y j) := by
  have split (l : ℕ) (hm : m ≤ l) (hl : l < h) (hu : T ≤ u l) :
      ∑ i ∈ Finset.Ico m h, y i =
        value t m l (y l) + ∑ i ∈ Finset.Ico (l+1) h, y i := by
    rw [← Finset.sum_Ico_consecutive y (by omega : m ≤ l+1) hl,
      Finset.sum_Ico_succ_top hm,value]
    exact congrArg (fun x => x+y l+∑ i ∈ Finset.Ico (l+1) h, y i)
      (Finset.sum_congr rfl fun j hj => hs j l (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hl hu)
  refine ⟨Finset.sum_nonneg (fun i _ => hn i),?_,?_⟩
  · rintro l v ⟨hm,hl,hv,ht,hu⟩
    rw [split l hm hl (by linarith)]
    have hh : v ≤ y l := by
      rw [he]
      exact le_min ht ((show v ≤ u l-T by linarith).trans (le_max_right ..))
    exact (add_le_add_right hh _).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hn i)))
  · intro hp
    obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    let s := (Finset.Ico m h).filter (fun i => 0 < y i)
    have hne : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne (hn j) (Ne.symm hj')⟩⟩
    let l := s.max' hne
    obtain ⟨hl,hy⟩ := Finset.mem_filter.mp (s.max'_mem hne)
    obtain ⟨hm,hh⟩ := Finset.mem_Ico.mp hl
    have hu : T < u l := by
      by_contra! h
      exact hy.not_ge (by rw [he]; exact (min_le_right ..).trans (max_le le_rfl (sub_nonpos.mpr h)))
    have hv : y l ≤ min (t l) (u l-T) := by
      rw [he,max_eq_right (sub_nonneg.mpr hu.le)]
    refine ⟨l,y l,⟨hm,hh,hy.le,hv.trans (min_le_left ..),?_⟩,?_⟩
    · linarith [hv.trans (min_le_right ..)]
    rw [split l hm hh hu.le,Finset.sum_eq_zero,add_zero]
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    apply le_antisymm _ (hn i)
    by_contra! hf
    exact (not_lt.mpr (show i ≤ l from Finset.le_max' s i
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hb⟩,hf⟩))) ha

end LeanLibrary.TerminalGuarantees
