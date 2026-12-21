module

public import LeanLibrary.ComplexDynamics.Tuning.ParameterTrace
public import LeanLibrary.ComplexDynamics.Tuning.PrimitiveDefect

/-! The return period divides all periodic access periods in the marked angular set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.ParabolicRoots
open LeanLibrary.ReturnLocus LeanLibrary.CenterPolynomial LeanLibrary.DynamicalRays
open LeanLibrary.PeriodicParameterLanding LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions
open LeanLibrary.CenterRootBijection LeanLibrary.ParameterFibers LeanLibrary.ExternalEscape

variable {c d w u : ℂ} {m n i j k : ℕ} {α β : ℝ} {D J K : Set ℂ}

theorem seed_exists (h : WakeData α β m w) : ∃ J, Seed α β m w J := by
  obtain ⟨J,hJ,_⟩ := unique_root_component (root_portrait h).1
  exact ⟨J,Seed.of_gap h hJ (root_portrait h).2.choose_spec⟩

theorem center_divides (h : WakeData α β m w) (hc : c ∈ returnLocus α β m w)
    (hn : 0 < n) (hp : c ∈ returnCenters n) : m+1 ∣ n := by
  obtain ⟨J,hs⟩ := seed_exists h
  obtain ⟨d,_,he⟩ := exists_parameter h hc
  have hf : IsPeriodicPt (quadraticMap c) n 0 := hp
  have hd : IsPeriodicPt (quadraticMap d) n 0 :=
    (he.center_iff hs n).mp (hf.const_mul (m+1)).eq
  have hk := hd.minimalPeriod_pos hn
  obtain ⟨D,hD,hi⟩ := exact_component (d:=d) hk rfl
  have hv := isPeriodicPt_iff_minimalPeriod_dvd.mp hf
  rw [he.center_period hD hi rfl] at hv
  exact (dvd_mul_right _ _).trans hv

theorem angular_divides (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (hn : 0 < n) (hp : periodicDirection n u) : m+1 ∣ n := by
  obtain ⟨c,hl,_⟩ := periodic_parameter_landing hn hp
  obtain ⟨_,_,p,hp',K,hK,_⟩ := landing_parabolic hn hp hl
  have hc := (return_angle_iff h hn (periodic_multiple hp (dvd_mul_left _ (m+1))) hl).mp
    ⟨periodic_multiple hp (dvd_mul_left _ (m+1)),hu⟩
  have hr : c ∈ exceptionSet n := ⟨p,K,hp',hK⟩
  obtain ⟨d,hd,hc'⟩ := center_of_root hr
  exact center_divides h ((center_root_membership h hc').mpr hc) hn hd

theorem cantor_forward (hu : u ∈ angularCantor α β m) (i : ℕ) :
    squareIter ((m+1)*i) u ∈ angularCantor α β m := by
  intro j
  rw [← iter_squareIter,← iter_squareIter,← iterate_add_apply,iter_squareIter]
  exact hu _

theorem late_repeat (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (hij : i < j) (he : squareIter i u = squareIter j u) : m+1 ∣ j-i := by
  obtain ⟨_,_,hx⟩ := orbit_in_arc h hu 0
  have hn : ‖u‖ = 1 := by rw [show u = _ from hx,direction_norm]
  have hp := ray_period_multiple hij hn he
  let k := (m+1)*i-i
  have he' : squareIter ((m+1)*i) u = squareIter k (squareIter i u) := by
    have hh : (m+1)*i = i+k := (Nat.add_sub_of_le (Nat.le_mul_of_pos_left i (Nat.succ_pos m))).symm
    rw [hh]
    simp only [squareIter,pow_add,pow_mul]
  have hf : periodicDirection (j-i) (squareIter ((m+1)*i) u) := by
    rw [he']
    refine ⟨by simp [squareIter,norm_pow,hn],?_⟩
    have heq : squareIter (j-i) (squareIter k (squareIter i u)) =
        squareIter k (squareIter (j-i) (squareIter i u)) := by
      simp only [squareIter,← pow_mul]
      rw [Nat.mul_right_comm]
    rw [heq,hp.2]
  exact angular_divides h (cantor_forward hu i) (Nat.sub_pos_of_lt hij) hf

end LeanLibrary.Tuning
