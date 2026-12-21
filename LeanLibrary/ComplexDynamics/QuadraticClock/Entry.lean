module

public import LeanLibrary.ComplexDynamics.QuadraticClock.Identify
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! QuadraticClock — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

open LeanLibrary.IncomingCompactness LeanLibrary.HornRamification
open LeanLibrary.LavaursAccess LeanLibrary.CuspInterior

def sectionAt (Z : ℂ → ℂ) (n : ℕ) := {w : ℂ | w ∈ basin ∧
  1 < (coord w + n).re ∧ 4 < (recPos w n).re ∧ 4 < (timer Z (coord w + n)).re}

theorem time_advance {n m : ℕ} (h : 4 < (recPos w n).re) (hm : n ≤ m) :
    4 < (recPos w m).re := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm n]
  linarith [march (by linarith : 1 < (recPos w n).re) i,Nat.cast_nonneg (α := ℝ) i]

variable (h : Parametrization Qzero Z)
include h

theorem section_open (n : ℕ) : IsOpen (sectionAt Z n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hm,hr,ht⟩
  have hc := (incoming_analytic z hz).continuousAt.add_const (n:ℂ)
  have he := (timer_analytic h (coord z+n) (show 1 ≤ (coord z+n).re from hm.le)).continuousAt
  filter_upwards [basin_open.mem_nhds hz,
    (continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds hm),
    (continuous_re.continuousAt.comp (continuous_rec hz n)).eventually (lt_mem_nhds hr),
    (continuous_re.continuousAt.tendsto.comp (he.tendsto.comp hc.tendsto)).eventually (lt_mem_nhds ht)]
      with w hw hw₁ hw₂ hw₃
  exact ⟨hw,hw₁,hw₂,hw₃⟩

theorem monotone : Monotone (sectionAt Z) := by
  rintro n m hm z ⟨hz,hc,hr,ht⟩
  refine ⟨hz,?_,time_advance hr hm,?_⟩
  · rw [add_re,natCast_re] at hc ⊢
    linarith [Nat.cast_le (α := ℝ) |>.mpr hm]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.cast_add,← add_assoc,timer_iterate h (show 1 ≤ (coord z+n).re from hc.le)]
  have he : 4 < (recPos (start Z (coord z+n)) 0).re := ht
  exact time_advance he (Nat.zero_le k)

theorem covered (hw : w ∈ basin) : ∃ n, w ∈ sectionAt Z n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1-(coord w).re)
  have hm' : 1 < (coord w+m).re := by rw [add_re,natCast_re];linarith
  have hc : coord w + m ∈ target := hm'.le
  obtain ⟨k,hk,hk'⟩ := (((goes_right hw).comp (tendsto_add_atTop_nat m)).eventually
    (eventually_gt_atTop 4) |>.and ((goes_right (inside h hc)).eventually
    (eventually_gt_atTop 4))).exists
  refine ⟨m+k,hw,?_,by rwa [Nat.add_comm],?_⟩
  · rw [Nat.cast_add,← add_assoc,add_re,natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rwa [Nat.cast_add,← add_assoc,timer_iterate h hc]

theorem section_value (hw : w ∈ sectionAt Z n) :
    (quadraticMap (1/4))^[n] w = start Z (coord w + n) := by
  obtain ⟨hb,hc,hr,ht⟩ := hw
  refine late_injective ?_ ht ?_
  · simpa only [recPos,centered,iterate_zero_apply,mem_ofPred_eq] using hr
  · exact (coord_eq (repeated_shift (represents hb) n)).trans
      (identifies h (show 1 ≤ (coord w+n).re from hc.le)).2.1.symm

end LeanLibrary.QuadraticClock
