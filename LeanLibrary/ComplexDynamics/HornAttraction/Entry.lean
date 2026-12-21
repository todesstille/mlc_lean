module

public import LeanLibrary.ComplexDynamics.HornAttraction.Drift

/-! HornAttraction — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

variable {ν : ℕ} {u v A : ℂ}
open LeanLibrary.QuadraticContact

theorem Petal.entry (P : Petal ν u) : ∃ n : ℕ, full^[n] 1 ∈ P.core := by
  by_contra! h
  let w : ℂ := ↑(P.R + 2)
  have hw : w ∈ rightOf P.R := show P.R < w.re by simp [w]
  have hd := norm_pos_iff.mpr (P.regular w hw)
  obtain ⟨n,hn⟩ := exists_nat_gt (12 * wall / ‖deriv P.i w‖)
  have hg : 0 < wall := zero_lt_one.trans wall_gt
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hh := P.reverse_deriv ⟨P.zero,h⟩ hw (Nat.cast_pos.mp hn')
  rw [le_div_iff₀ hn'] at hh
  rw [div_lt_iff₀ hd] at hn
  nlinarith

theorem Petal.invariant (P : Petal ν u) : MapsTo full P.core P.core := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,P.abel.mapsTo hw,P.intertwine _ hw⟩

theorem Petal.shared (P : Petal ν u) (T : Petal ν v) : (P.core ∩ T.core).Nonempty := by
  obtain ⟨n,hn⟩ := P.entry
  obtain ⟨k,hk⟩ := T.entry
  exact ⟨full^[k+n] 1,by rw [iterate_add_apply]; exact P.invariant.iterate k hn,
    by rw [add_comm,iterate_add_apply]; exact T.invariant.iterate n hk⟩

theorem Petal.label (P : Petal ν u) (hn : 0 < ν)
    (hu : direction ν A u) (hw : w ∈ rightOf P.R) :
    -(ν:ℂ)*A*(P.i w)^ν = w⁻¹ := by
  rw [P.formula,mul_pow,← mul_assoc,hu.2,one_mul,
    chart_power (ne_zero_of_re_pos (P.pos.trans hw)) hn]

theorem Petal.unique (P : Petal ν u) (T : Petal ν v) (hn : 0 < ν)
    (hu : direction ν A u) (hv : direction ν A v) : u = v := by
  obtain ⟨z,⟨w,hw,rfl⟩,s,hs,he⟩ := P.shared T
  have hh : s = w := inv_injective ((T.label hn hv hs).symm.trans (by
    rw [he]; exact P.label hn hu hw))
  subst s
  rw [P.formula,T.formula] at he
  exact mul_right_cancel₀ (exp_ne_zero _) he.symm

theorem one_petal : Dynamics.HasParabolicPetalNumber full 0 1 := by
  obtain ⟨ν,hν⟩ := order
  obtain ⟨A,U,hu,h⟩ := petal_family hν
  have hh : U.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    exact (h x hx).2.some.unique (h y hy).2.some hν.pos (h x hx).1 (h y hy).1)
  have he : ν = 1 := le_antisymm (hu ▸ hh) hν.one_le
  exact he ▸ hν

end LeanLibrary.HornAttraction
