module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Propagation

/-! RepellingAccess — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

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

/-- Closed postcritical set, including the parabolic puncture. -/
def post := insert (0:ℂ) (range (fun n : ℕ => full^[n] 1))

theorem post_compact : IsCompact post := critical_limit.isCompact_insert_range

theorem post_free : avoidsMark postᶜ := by
  refine ⟨fun h => h (Or.inl rfl),fun n h => h (Or.inr ?_)⟩
  exact ⟨n,rfl⟩

theorem valid_lift (hn : 0 < n) (hx : full^[n] x ∉ post) : x ∈ turn '' region := by
  have ha := (free_after post_free (n := n) (x := x) hx).1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply] at hx
  exact (valid (free_after post_free (n := m) (x := full x) hx).1).resolve_left ha

variable {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X → ℂ} {i j : X}

/-- Uniqueness of continuous lifts of arbitrary iterates, on connected sets
which need not be open. -/
theorem unique (hc : IsPreconnected A) (hp : ContinuousOn p A) (hq : ContinuousOn q A)
    (hu : ∀ i ∈ A, full^[n] (p i) ∉ post)
    (he : ∀ i ∈ A, full^[n] (p i) = full^[n] (q i))
    (hi : i ∈ A) (hv : p i = q i) : EqOn p q A := by
  have hl (a : X) (ha : a ∈ A) : ∀ᶠ b in 𝓝[A] a, p a = q a ↔ p b = q b := by
    by_cases h : p a = q a
    · obtain ⟨h0,h1⟩ := unramified post_free (n := n) (x := p a) (hu a ha)
      have hd := h0.hasStrictDerivAt.eventually_left_inverse h1
      have hh := hq a ha
      rw [ContinuousWithinAt,← h] at hh
      filter_upwards [self_mem_nhdsWithin,(hp a ha).eventually hd,hh.eventually hd]
        with b hb hb' hb''
      rw [he b hb] at hb'
      exact iff_of_true h (hb'.symm.trans hb'')
    · have hne := ((hp a ha).sub (hq a ha)).eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr h))
      exact hne.mono fun b hb => iff_of_false h (sub_ne_zero.mp hb)
  intro j hj
  exact (hc.induction₂ (fun a b => p a = q a ↔ p b = q b) hl
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hi hj).mp hv

end LeanLibrary.RepellingAccess
