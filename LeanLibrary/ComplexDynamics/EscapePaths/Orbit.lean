module

public import LeanLibrary.ComplexDynamics.EscapePaths.Step

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.HornCovering

/-- Only the regular part of the covering is used to pull back motions. -/
structure Sheet (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  op : IsOpen D
  bd : Bornology.IsBounded D
  inside : (0 : ℂ) ∈ D
  fixed : F 0 = 0
  hol : AnalyticOnNhd ℂ F D
  cover : IsCoveringMapOn (D.indicator F) regular_values

def mark (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | n+1 => fun v => v * F (mark F n v)

variable {F : ℂ → ℂ} {D : Set ℂ} {k i j : ℕ} {u v p : ℂ}

@[simp] theorem initial : mark F 0 v = v := rfl
theorem advance : mark F (i+1) v = v * F (mark F i v) := rfl

def Active (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (v : ℂ) : Prop :=
  ∀ i < k, mark F i v ∈ D

structure Exit (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (v : ℂ) : Prop where
  before : Active F D k v
  exit : mark F k v ∉ D

theorem Sheet.analytic (s : Sheet F D) (h : Active F D k v) (hi : i ≤ k) :
    AnalyticAt ℂ (mark F i) v := by
  induction i with
  | zero => exact analyticAt_id
  | succ i ih =>
    exact analyticAt_id.mul ((s.hol _ (h i hi)).comp (ih (by omega)))

theorem Sheet.active_open (s : Sheet F D) (k : ℕ) : IsOpen {v | Active F D k v} := by
  refine isOpen_iff_mem_nhds.mpr fun v h => (eventually_all_finite (finite_Iio k)).mpr ?_
  intro i hi
  exact (s.analytic h (le_of_lt hi)).continuousAt.eventually (s.op.eventually_mem (h i hi))

theorem Exit.ne (h : Exit F D k v) (hij : i < j) (hj : j ≤ k) :
    mark F i v ≠ mark F j v := by
  intro he
  have H (n : ℕ) : mark F (i+n) v = mark F (j+n) v := by
    induction n with
    | zero => exact he
    | succ n ih => rw [Nat.add_succ,Nat.add_succ,advance,advance,ih]
  apply h.exit
  rw [← Nat.add_sub_of_le hj,← H (k-j)]
  exact h.before _ (by omega)

theorem Exit.nz (h : Exit F D k v) (s : Sheet F D) (hi : i ≤ k) : mark F i v ≠ 0 := by
  intro he
  have H (n : ℕ) : mark F (i+n) v = 0 := by
    induction n with
    | zero => exact he
    | succ n ih => rw [Nat.add_succ,advance,ih,s.fixed,mul_zero]
  apply h.exit
  rw [← Nat.add_sub_of_le hi,H]
  exact s.inside

theorem Exit.param (h : Exit F D k v) (s : Sheet F D) : v ≠ 0 :=
  h.nz s (Nat.zero_le k)

theorem Exit.regular (h : Exit F D k v) (s : Sheet F D) (hi : i < k) :
    F (mark F i v) ∈ regular_values := by
  constructor
  · intro he
    exact h.nz s hi (by rw [advance,he,mul_zero])
  · intro he
    exact h.ne (Nat.zero_lt_succ i) hi (by rw [advance,he,mul_one,initial])

theorem Sheet.on_cover (_s : Sheet F D) (hu : D.indicator F u ∈ regular_values) :
    u ∈ D := by
  by_contra hn
  exact hu.1 (indicator_of_notMem hn F)

theorem Sheet.cover_analytic (s : Sheet F D) :
    AnalyticOnNhd ℂ (D.indicator F) (D.indicator F ⁻¹' regular_values) := by
  intro w hw
  have hd := s.on_cover hw
  exact (s.hol _ hd).congr ((s.op.eventually_mem hd).mono fun _ hz => (indicator_of_mem hz F).symm)

theorem Exit.deriv_ne (h : Exit F D k v) (s : Sheet F D) (hi : i < k) :
    deriv F (mark F i v) ≠ 0 := by
  have hu := h.before i hi
  have hr : D.indicator F (mark F i v) ∈ regular_values := by
    rw [indicator_of_mem hu]
    exact h.regular s hi
  obtain ⟨e,he,hf⟩ := s.cover.isLocalHomeomorphOn _ hr
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (s.hol _ hu)).mp
  refine ⟨e.source ∩ D,inter_mem (e.open_source.mem_nhds he) (s.op.mem_nhds hu),?_⟩
  intro x hx y hy heq
  apply e.injOn hx.1 hy.1
  rw [← hf,indicator_of_mem hx.2,indicator_of_mem hy.2,heq]

end LeanLibrary.EscapePaths
