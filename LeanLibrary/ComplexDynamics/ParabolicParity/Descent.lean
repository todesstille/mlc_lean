module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Jump
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! ParabolicParity — Descent. -/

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

theorem descends (hc : Parabolic q c) (ht : t ∈ Ico (0:ℝ) 1) (hx : Touch c t)
    (he : squareIter (q+k) (direction t) = squareIter k (direction t)) :
    squareIter q (direction t) = direction t := by
  induction k with
  | zero => simpa [squareIter] using he
  | succ k ih => exact ih ((jump_iff he).mp (periodic_jump hc ht hx (Nat.succ_pos k)))

/-- The impression of a strictly preperiodic angle contains no
parabolic parameter, even if the arrival is not assumed radial. -/
theorem period_at_tip (hc : Parabolic q c) (hu : ‖u‖ = 1) (hx : c ∈ impression u)
    (he : squareIter (q+k) u = squareIter k u) : periodicDirection q u := by
  refine ⟨hu,?_⟩
  by_contra hn
  have hh (n : ℕ) (hn' : 0 < n) (hp : squareIter n u = u) : False := by
    have hg := (periodic_multiple (show periodicDirection n u from ⟨hu,hp⟩)
      (Nat.dvd_mul_right n k)).2
    have hl := Nat.le_mul_of_pos_left k hn'
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl
    have ht : squareIter (q+(n*k)) u = squareIter (n*k) u := by
      rw [hi,← Nat.add_assoc,square_comp (q+k) i,he,square_comp]
    rw [add_comm,square_comp,hg] at ht
    exact hn ht
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  exact hn (descends hc ht ⟨hx,fun n h h' => (hh n h h').elim⟩ he)

theorem access_at_tip (hc : Parabolic q c) (hu : ‖u‖ = 1)
    (hl : ParameterLands u c) (he : squareIter (q+k) u = squareIter k u) :
    u ∈ parameterAccess c :=
  ⟨hl,q,parabolic_positive hc,period_at_tip hc hu (landing_in_impression hu hl) he⟩

end LeanLibrary.ParabolicParity
