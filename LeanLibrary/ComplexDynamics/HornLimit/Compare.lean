module

public import LeanLibrary.ComplexDynamics.PetalReading.Result

/-! Convergence to the normalized horn on a common disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornLimit

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

/-- Compare the two projections by reading the actual full return after
an additional m steps. The total delay m is fixed before the period. -/
theorem forward (h : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
    (hC : 0 < C) (hm : l+3 ≤ m)
    (hn : 2*C+M+m+6 ≤ n)
    (hx : 1 < x.re) (hx' : x.re ≤ M)
    (ht : turn x ∈ ball (0:ℂ) (3/2)) :
    horn G u (turn x) = printMark n m C δ Y u
      ((quadraticMap (plane n u))^[n+1] (row n Y u x)) := by
  have hb := h.width_bound hu
  have hl : (l:ℝ)+3 ≤ m := by exact_mod_cast hm
  have hw : x.re+l ≤ width n C u+1 := by linarith
  obtain ⟨v,j,hv,hv',hj,hj',he,hf⟩ :=
    flight (h.panel hu) hx.le hw (by rw [multiplier_eq];exact h.domain hu ht)
  rw [multiplier_eq] at he
  have ha : j < m+(n+1) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast;linarith
  let k := (m+(n+1))-j
  have hk : k+j = m+(n+1) := Nat.sub_add_cancel ha.le
  have hkr := congrArg (Nat.cast (R := ℝ)) hk
  push_cast at hkr
  have hs : v+k ∈ gate n C δ u := by
    refine ⟨hu,?_,?_⟩ <;> rw [add_re,natCast_re]
    · have hk' : (0:ℝ) < k := by exact_mod_cast Nat.sub_pos_of_lt ha
      linarith
    · linarith
  have hq : row n Y u (v+k) = advance n m u
      ((quadraticMap (plane n u))^[n+1] (row n Y u x)) := by
    have hg : v ∈ band (width n C u+1) :=
      ⟨hv,by linarith [(h.panel hu).clear.room]⟩
    rw [row,← walk (h.panel hu) hg (n := k) (by linarith),← hf,← iterate_add_apply,hk,
      iterate_add_apply]
    rfl
  rw [printMark,h.value hs hq]
  change project (G u) (turn u) (turn x) = _
  rw [he,← turn_shift (v+k-m) m,sub_add_cancel,turn_shift]

end LeanLibrary.HornLimit
