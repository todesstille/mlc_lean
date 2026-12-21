module

public import LeanLibrary.ComplexDynamics.TunedRayOffsets.Last

/-! TunedRayOffsets — Orbit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayOffsets

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.SecondAccessCap

theorem full_period (g : Q ≠ cusp) (hm : 1 < m)
    (hq : Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) : Q.time = m := by
  rcases hq with hq|hq
  · exact primary_time hm hq
  have hc := ray_mem g false
  have hv := (periodic_parameter_pair Q.parabolic (Root.nontrivial.mpr g)).2 _ hc
  have hu := access_reflect hc
  rw [hq,conj_conj] at hu
  obtain ⟨x,hx,he⟩ := vertex_access hm hu
  have hw := RayClock.exact_sides hm hx
  rw [he] at hw
  have eq (z : ℂ) (i : ℕ) : squareIter i (conj z) = conj (squareIter i z) := by
    simp [squareIter]
  rcases lt_trichotomy Q.time m with h|h|h
  · exact False.elim (hw.2 _ Q.positive h (by rw [eq,hv.1.2]))
  · exact h
  have hh := hw.1.2
  rw [eq] at hh
  exact False.elim (hv.2 _ (by omega) h ((starRingEnd ℂ).injective hh))

theorem opposite (k : ℕ) (g : Q ≠ cusp)
    (hq : Q.point = plane (k+2) 0 ∨ Q.point = conj (plane (k+2) 0)) (j : Bool) :
    bit g j k ≠ bit g j (k+1) := by
  have hu := ray_mem g j
  rcases hq with hq|hq
  · rw [hq] at hu
    exact (last_pair k hu).1
  have hv := access_reflect hu
  rw [hq,conj_conj] at hv
  have hh := (last_pair k hv).2
  rw [conj_conj] at hh
  exact hh

/-- Actual access, full-period fixed point and the exact affine word,
all with the same lift of the angle. -/
theorem period_word (h : P ≠ cusp) (g : Q ≠ cusp) (j : Bool) :
    ∃ t ∈ Icc (frame h).a (frame h).b,
      direction t = ray (nonunit_tune h Q) j ∧
      pullWord (frame h).a (frame h).b (frame h).m
        (fun i : Fin Q.time => bit g j i) t = t := by
  let V := frame h
  let y := ray (nonunit_tune h Q) j
  obtain ⟨t,ht,he⟩ := orbit_trace V.wake (ray_angular h Q j) Q.time
  have hh := ((word_trace V.wake _ ht).mp he).1
  have hr := ray_mem (nonunit_tune h Q) j
  rw [root_access (frame (nonunit_tune h Q)).wake] at hr
  have hp := (endpoint_fixed (frame (nonunit_tune h Q)).wake hr).eq
  rw [Root.Frame.length,tune_time] at hp
  rw [iter_squareIter,Root.Frame.length,hp] at hh
  have hd : (fun i : Fin Q.time => bit g j i) =
      digits V.a V.b V.m Q.time y := by
    funext i
    rw [digits,iter_squareIter,V.length]
    exact (ray_digits h g j i).symm
  refine ⟨t,ht,hh.symm,?_⟩
  rw [hd]
  apply gap_injective (SatelliteNesting.root_portrait V.wake).2.choose_spec.upper
    (word_maps V.wake _ ht) ht
  exact he.symm.trans hh

end LeanLibrary.TunedRayOffsets
