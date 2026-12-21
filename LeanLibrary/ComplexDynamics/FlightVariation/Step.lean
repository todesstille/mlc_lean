module

public import LeanLibrary.ComplexDynamics.TransitGreen.Result

/-! Exact variation along a real critical passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightVariation

open Complex Function Set Filter Metric Topology
open LeanLibrary.RealPassage

variable {i j k n m : ℕ} {c w d z : ℂ} {B R ε : ℝ}

def reference (n : ℕ) : ℂ := 1/4 + (speed n:ℂ)^2

def drift (n k : ℕ) := (flight n k)^2 + (speed n)^2

def change (n : ℕ) (c w : ℂ) (k : ℕ) :=
  ((quadraticMap c)^[k] w - 1/2 - flight n k) / (drift n k : ℂ)

theorem pos (hn : 0 < n) (k : ℕ) : 0 < drift n k := by
  have hh := speed_pos hn
  unfold drift
  positivity

theorem flight_step (n k : ℕ) : flight n (k+1) = flight n k + drift n k :=
  iterate_succ_apply' _ _ _

theorem flight_mono (n : ℕ) : Monotone (flight n) :=
  monotone_nat_of_le_succ (fun i => by rw [flight_step]; exact le_add_of_nonneg_right (by unfold drift;positivity))

theorem drift_step (n k : ℕ) : drift n (k+1) = drift n k *
    (1+2*flight n k+drift n k) := by
  unfold drift
  rw [flight_step,drift]
  ring

theorem recover (hn : 0 < n) (c w : ℂ) (k : ℕ) :
    (quadraticMap c)^[k] w =
      1/2 + flight n k + (drift n k : ℂ) * change n c w k := by
  rw [change,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (pos hn k).ne')]
  ring

theorem variation (hn : 0 < n) (c w : ℂ) (k : ℕ) :
    change n c w (k+1) - change n c w k =
      (c-reference n) / (drift n (k+1) : ℂ) +
        ((drift n k : ℂ)^2 / drift n (k+1)) * (change n c w k ^ 2 - change n c w k) := by
  have hd := ofReal_ne_zero.mpr (pos hn (k+1)).ne'
  conv_lhs => lhs;rw [change,iterate_succ_apply',recover hn,quadraticMap]
  rw [reference]
  field_simp
  rw [drift_step,flight_step]
  push_cast
  generalize change n c w k = u
  unfold drift
  push_cast
  ring

end LeanLibrary.FlightVariation
