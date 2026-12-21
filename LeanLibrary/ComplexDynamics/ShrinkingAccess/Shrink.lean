module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Collapse

/-! ShrinkingAccess — Shrink. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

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

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess
variable {G : ℕ → ℂ → ℂ} {c : ℂ}

theorem bounded_branch (hc : IsPreconnected U) (hh : ContinuousOn f U)
    (hx : x ∈ U) (ha : ‖f x‖ < wall) (hm : MapsTo f U projected) :
    ∀ z ∈ U, ‖f z‖ < wall := by
  intro z hz
  by_contra! hh'
  obtain ⟨w,hw,he⟩ := hc.intermediate_value hx hz hh.norm
    (show wall ∈ Icc ‖f x‖ ‖f z‖ from ⟨ha.le,hh'⟩)
  exact wall_free (hm hw) he

def terminates (x : ℂ) := ∃ n : ℕ, full^[n] x = 0

theorem terminates_back {x : ℂ} (ht : terminates (full^[n] x)) : terminates x := by
  obtain ⟨m,hm⟩ := ht
  exact ⟨m+n,by rw [iterate_add_apply,hm]⟩

theorem no_late_preimage {d : ℕ → ℕ} (ht : Tendsto d atTop atTop)
    (hg : ∀ n z, z ∈ U → full^[d n] (G n z) ≠ 0) (hy : terminates y) :
    ∀ᶠ n in atTop, ∀ z ∈ U, G n z ≠ y := by
  obtain ⟨m,hm⟩ := hy
  filter_upwards [ht.eventually (eventually_ge_atTop m)] with n hn z hz he
  apply hg n z hz
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hn
  rw [he,hl,add_comm,iterate_add_apply,hm,HornAttraction.iterate_zero]

theorem shrinking (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ n, DifferentiableOn ℂ (G n) U)
    (hu : ∀ n, MapsTo (G n) U projected)
    (hx : x ∈ U) (hb : ∀ n, ‖G n x‖ < wall)
    (ht : Tendsto (fun n => G n x) atTop (𝓝 c))
    {d : ℕ → ℕ} (he : Tendsto d atTop atTop)
    (hg : ∀ n z, z ∈ U → full^[d n] (G n z) ≠ 0)
    (hf : ∀ n, terminates (G n x)) :
    TendstoLocallyUniformlyOn G (fun _ => c) atTop U := by
  refine collapse ho hc hd (fun n z hz =>
    (bounded_branch hc (hd n).continuousOn hx (hb n) (hu n) z hz).le) hx ht ?_
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => no_late_preimage he hg (hf n))

end LeanLibrary.ShrinkingAccess
