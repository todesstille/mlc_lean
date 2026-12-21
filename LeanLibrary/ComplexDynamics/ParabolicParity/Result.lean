module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Descent
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! ParabolicParity — Result. -/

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

theorem jump_multiple (hc : Parabolic q c) (ht : t ∈ Ico (0:ℝ) 1) (hx : Touch c t)
    (hn : 0 < n) (j : ℕ) : Even (jump (j*q) n t) := by
  induction j with
  | zero => simp [jump]
  | succ j ih =>
    have hh := (periodic_jump hc ht hx (show 0 < j*q+n by omega)).add ih
    unfold jump at hh ⊢
    rw [Nat.succ_mul,add_comm (j*q),Nat.add_assoc]
    convert hh using 1
    abel

theorem no_strict_preperiod (hc : Parabolic q c) (hu : ‖u‖ = 1)
    (hx : c ∈ impression u) (hn : 0 < n)
    (he : squareIter (k+n) u = squareIter k u) :
    ∃ j : ℕ, 0 < j ∧ periodicDirection j u := by
  by_contra ht
  obtain ⟨t,hl,rfl⟩ := normalized_direction hu
  have hh : Touch c t := ⟨hx,fun j hj he => (ht ⟨j,hj,hu,he⟩).elim⟩
  have hp : periodicDirection n (squareIter k (direction t)) := by
    refine ⟨?_,by rwa [square_comp] at he⟩
    simp [squareIter,norm_pow,hu]
  have hg := (periodic_multiple hp (Nat.dvd_mul_right n q)).2
  have hr : squareIter (n*q+k) (direction t) = squareIter k (direction t) := by
    rw [Nat.add_comm,square_comp];exact hg
  apply ht
  refine ⟨n*q,Nat.mul_pos hn (parabolic_positive hc),hu,?_⟩
  clear hp hg he
  induction k with
  | zero => simpa [squareIter] using hr
  | succ k ih => exact ih ((jump_iff hr).mp (jump_multiple hc hl hh (Nat.succ_pos k) n))

/-- The periodic fiber exhausts *all* eventually periodic accesses
at a parabolic parameter. -/
theorem rational_access (hc : Parabolic q c) (hu : ‖u‖ = 1)
    (hl : ParameterLands u c) (hn : 0 < n)
    (he : squareIter (k+n) u = squareIter k u) :
    u ∈ parameterAccess c :=
  ⟨hl,no_strict_preperiod hc hu (landing_in_impression hu hl) hn he⟩

end LeanLibrary.ParabolicParity
