module

public import LeanLibrary.ComplexDynamics.HornAttraction.Critical

/-! HornAttraction — Result. -/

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

/-- The projected critical value stays in the natural domain forever and
converges to the parabolic end. No extension value is used by this orbit. -/
theorem attraction : (∀ n : ℕ, renorm^[n] 1 ∈ turn '' region) ∧
    Tendsto (fun n : ℕ => renorm^[n] 1) atTop (𝓝 0) := by
  constructor
  · intro n
    rw [critical_iterate]
    exact (crit_in_domain n).resolve_left (crit_ne_zero n)
  · simp_rw [critical_iterate]; exact critical_limit

theorem transit (n : ℕ) :
    (lavaurs (-1))^[n] 0 ∈ basin ∧
    turn (coord ((lavaurs (-1))^[n] 0)) = renorm^[n] 1 := by
  induction n with
  | zero =>
    exact ⟨incoming_iff.mp ⟨_,FlightTransport.origin⟩,by
      simp only [iterate_zero_apply,coord_eq FlightTransport.origin,turn_jet.2.1]⟩
  | succ n ih =>
    let w := (lavaurs (-1))^[n] 0
    let s := -1 + coord w
    have hh : turn s = renorm^[n] 1 := by
      rw [← ih.2]
      exact (AbelSeam.turn_shift s).symm.trans (by
        rw [show s + 1 = coord w by dsimp [s]; ring])
    obtain ⟨t,ht,he⟩ := attraction.1 n
    have hs := (deck ht (hh.trans he.symm)).1
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ⟨hs,(turn_horn s).symm.trans ((semiconjugacy hs).symm.trans
      (congrArg renorm hh))⟩

theorem nonescaping (k : ℕ) : LavaursCapture.ready (-1) k 0 ∧
    (lavaurs (-1))^[k] 0 ∈ basin :=
  ⟨fun i _ => (transit i).1,(transit k).1⟩

/-- Kapiamba (v1), the full height window in Proposition 6.4 in a compact
subset of the incoming basin. Inclusion in the special petal is separate. -/
theorem central_window {p : ℤ} (hp : p ≠ 0) (hk : 0 < k) :
    ∃ V, IsCompact V ∧ V ⊆ basin ∧ ∃ N : ℕ, ∃ δ > (0:ℝ),
      ∀ n ≥ N, ∀ u ∈ ball (-1:ℂ) δ, PeriodicWindow.segment k p 1 2 V n u :=
  PeriodicWindow.two_scales (by simp) hp hk (nonescaping (k+1)).1
    (stays_filled (nonescaping (k+1)).2)

end LeanLibrary.HornAttraction
