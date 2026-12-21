module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Counting
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! ParabolicParity — Jump. -/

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

def jump (q n : ℕ) (t : ℝ) : ℤ := ⌊den (q+n)*t⌋ - ⌊den n*t⌋

theorem jump_change {k : ℤ} (he : angleAfter (q+n) t = angleAfter n t + (k:ℝ)) :
    jump q n t = k := by
  unfold angleAfter at he
  rw [jump,show den (q+n)*t = den n*t+(k:ℝ) by unfold den;linarith,
    Int.floor_add_intCast,add_sub_cancel_left]

theorem jump_iff (he : squareIter (q+(n+1)) (direction t) = squareIter (n+1) (direction t)) :
    Even (jump q (n+1) t) ↔ squareIter (q+n) (direction t) = squareIter n (direction t) := by
  rw [← angle_power,← angle_power] at he ⊢
  obtain ⟨i,hi⟩ := equal_phase_period he
  rw [jump_change hi]
  rw [← Nat.add_assoc,angle_next,angle_next] at hi
  constructor
  · rintro ⟨j,rfl⟩
    push_cast at hi
    rw [show angleAfter (q+n) t = angleAfter n t+(j:ℝ) by linarith,direction_periodic]
  intro hh
  obtain ⟨j,hj⟩ := equal_phase_period hh
  refine ⟨j,?_⟩
  have he : (i:ℝ) = j+(j:ℝ) := by linarith
  exact_mod_cast he

theorem parity (hc : Parabolic q c) (hl : l ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hx : Touch c l) (hy : Touch c t) (hn : 0 < n) :
    Even (jump q n t - jump q n l) := by
  have order {s v : ℝ} (hs : 0 ≤ s) (hv : v < 1) (h : s ≤ v)
      (hx : Touch c s) (hy : Touch c v) : Even (jump q n v - jump q n s) := by
    have hh := (count hs hv h hx hy (show 0 < q+n by omega)).sub (count hs hv h hx hy hn)
    rw [same_grid hc hn] at hh
    unfold jump
    convert hh using 1
    abel
  rcases le_total l t with h|h
  · exact order hl.1 ht.2 h hx hy
  rw [← neg_sub (jump q n l) (jump q n t)]
  exact (order ht.1 hl.2 h hy hx).neg

theorem periodic_jump (hc : Parabolic q c) (ht : t ∈ Ico (0:ℝ) 1)
    (hy : Touch c t) (hn : 0 < n) : Even (jump q n t) := by
  obtain ⟨w,hw,hℓ⟩ := LeanLibrary.ParabolicAccessPeriod.formal_parameter_ray hc
  obtain ⟨s,hs,rfl⟩ := normalized_direction hw.1.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he (j : ℕ) : squareIter (q+j) (direction s) = squareIter j (direction s) := by
    rw [square_comp,hw.1.2]
  have h := (parity hc hs ht (touches hℓ) hy (Nat.succ_pos m)).add
    ((jump_iff (he (m+1))).mpr (he m))
  rwa [sub_add_cancel] at h

end LeanLibrary.ParabolicParity
