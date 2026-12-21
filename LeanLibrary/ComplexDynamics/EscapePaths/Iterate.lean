module

public import LeanLibrary.ComplexDynamics.EscapePaths.Motion

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {D : Set ℂ} {k : ℕ} {v : ℂ} {r : ℝ} {Z : ℕ → ℂ → ℂ}

def Pull (F : ℂ → ℂ) (k : ℕ) (v : ℂ) (r : ℝ) (Z X : ℕ → ℂ → ℂ) : Prop :=
  ∀ i < k, ∀ u ∈ ball v r, Z (i+1) u = Z 0 u * F (X i u)

theorem Motion.next (h : Motion F D k v r Z) (s : Sheet F D) (hr : 0 < r)
    (e : Exit F D k v) : ∃ X, Motion F D k v r X ∧ Pull F k v r Z X := by
  choose! Y hY hc hd hg using fun i hi => h.lift_one s hr (i := i) hi
  let X (i : ℕ) := if i < k then Y i else fun _ : ℂ => mark F k v
  have hb (i : ℕ) (hi : i < k) : X i = Y i := ite_eq_left hi
  have hl : X k = fun _ => mark F k v := ite_eq_right (lt_irrefl _)
  have hm (i : ℕ) (hi : i < k) : MapsTo (X i) (ball v r) D := by
    rw [hb i hi]
    exact hd i hi
  have hp : Pull F k v r Z X := by
    intro i hi u hu
    rw [hb i hi,hg i hi u hu,mul_div_cancel₀ _ (h.nz u hu _ (Nat.zero_le k))]
  refine ⟨X,⟨?_,?_,hm,fun u => congrFun hl u,?_,?_⟩,hp⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact congrFun hl _
    · rw [hb i hi,hc i hi]
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [hl]; exact fun _ _ => analyticAt_const
    · rw [hb i hi]; exact hY i hi
  · intro u hu i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [hl]; exact e.nz s le_rfl
    · intro hz
      exact h.nz u hu _ hi (by rw [hp i hi u hu,hz,s.fixed,mul_zero])
  · intro u hu i j hij hj he
    have hi := hij.trans_le hj
    rcases hj.eq_or_lt with rfl | hj
    · exact e.exit (by rw [← congrFun hl u,← he]; exact hm i hi hu)
    · exact h.sep u hu _ _ (Nat.succ_lt_succ hij) hj (by rw [hp i hi u hu,hp j hj u hu,he])

theorem Exit.motions (e : Exit F D k v) (s : Sheet F D) :
    ∃ r > 0, ∃ Z : ℕ → ℕ → ℂ → ℂ, Z 0 = seed F k v ∧
      (∀ n, Motion F D k v r (Z n)) ∧ ∀ n, Pull F k v r (Z n) (Z (n+1)) := by
  obtain ⟨r,hr,h0⟩ := e.seed_disk s
  let T := {Z // Motion F D k v r Z}
  have h (x : T) : ∃ y : T, Pull F k v r x.val y.val := by
    obtain ⟨Y,hY,hp⟩ := x.property.next s hr e
    exact ⟨⟨Y,hY⟩,hp⟩
  choose f hf using h
  let X (n : ℕ) := (f^[n]) (⟨_,h0⟩ : T)
  refine ⟨r,hr,fun n => (X n).val,rfl,fun n => (X n).property,fun n => ?_⟩
  have he : X (n+1) = f (X n) := Function.iterate_succ_apply' _ _ _
  dsimp only
  rw [he]
  exact hf _

end LeanLibrary.EscapePaths
