module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem return_factor {d : ℕ} {c z : ℂ} {D : ℂ × ℂ × ℂ → ℂ}
    (hd : Continuous D)
    (hs : ∀ a x y, (quadraticMap a)^[d] x - (quadraticMap a)^[d] y =
      (x-y) * D (a,x,y))
    (hf : (quadraticMap c)^[d] z = z) (hv : D (c,z,z) = 1) (k : ℕ) :
    ∃ A : ℂ × ℂ → ℂ, Continuous A ∧ A (c,z) = k ∧
      ∀ a x, (quadraticMap a)^[d*k] x - x = ((quadraticMap a)^[d] x - x) * A (a,x) := by
  -- BEGIN PROOF
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 0, continuous_const, by simp, fun a x ↦ by simp⟩
  | succ k ih =>
    obtain ⟨A, hAcont, hA, hfactor⟩ := ih
    let T (a : ℂ) := (quadraticMap a)^[d]
    let B (w : ℂ × ℂ) := 1 + A w * D (w.1, (quadraticMap w.1)^[d*k] w.2, w.2)
    have hB : Continuous B :=
      continuous_const.add (hAcont.mul (hd.comp
        (continuous_fst.prodMk ((joint_continuity (d*k)).1.prodMk continuous_snd))))
    have hfixed : IsFixedPt (T c) z := hf
    have hfixk : (quadraticMap c)^[d*k] z = z := by
      rw [Function.iterate_mul]
      exact (hfixed.iterate k).eq
    refine ⟨B, hB, ?_, ?_⟩
    · simp [B, hfixk, hv, hA, Nat.cast_succ, add_comm]
    · intro a x
      rw [show d * k.succ = d + d*k by rw [Nat.mul_succ, Nat.add_comm],
        Function.iterate_add_apply]
      change T a ((quadraticMap a)^[d*k] x) - x =
        (T a x - x) * (1 + A (a,x) * D (a, (quadraticMap a)^[d*k] x, x))
      calc
        _ = (T a ((quadraticMap a)^[d*k] x) - T a x) + (T a x - x) := by ring
        _ = _ := by
          rw [show T a ((quadraticMap a)^[d*k] x) - T a x =
            (((quadraticMap a)^[d*k] x) - x) * D (a, (quadraticMap a)^[d*k] x, x)
            from hs a _ x, hfactor a x]
          ring
  -- END PROOF

end LeanLibrary.BoundaryExtension
