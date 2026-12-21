module

public import LeanLibrary.ComplexDynamics.EscapePaths.Down

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

theorem distinguish (h : u ≠ v) : ∃ n : ℕ, trace (u-n) ≠ trace (v-n) := by
  by_contra! hh
  have he := (earlier_gap u).congr (f₂ := fun n : ℕ =>
    position (v-n) + (FlightTransport.out n : ℂ)⁻¹)
    (fun n => by rw [position_formula,position_formula,hh])
  exact h (sub_left_inj.mp (tendsto_nhds_unique he (earlier_gap v)))

/-- Two lifts with the same Fatou coordinate have eventually identical
forward itineraries, by injectivity far enough in the attracting petal. -/
theorem merge (hu : u ∈ region) (hv : v ∈ region) (hh : horn u = horn v) :
    ∃ n : ℕ, trace (u+n) = trace (v+n) := by
  obtain ⟨n,h1,h2⟩ := (((goes_right hu).eventually (eventually_gt_atTop 4)).and
    ((goes_right hv).eventually (eventually_gt_atTop 4))).exists
  have he := ((period u n).2 hu).trans ((congrArg (· + (n:ℂ)) hh).trans ((period v n).2 hv).symm)
  refine ⟨n,late_injective ?_ ?_ (sub_left_inj.mp he)⟩
  · rw [← TransitEnds.iterate]; exact h1
  · rw [← TransitEnds.iterate]; exact h2

theorem flip_at (hu : u ∈ region) (hv : v ∈ region) (hh : horn u = horn v)
    (hn : trace u ≠ trace v) :
    ∃ n : ℕ, trace (u+n) ≠ trace (v+n) ∧ Q (trace (u+n)) = Q (trace (v+n)) := by
  classical
  have H := merge hu hv hh
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find H ≠ 0 by
    intro hz; have h := Nat.find_spec H; rw [hz] at h; exact hn (by simpa using h))
  have h := Nat.find_spec H
  rw [he,Nat.cast_succ,← add_assoc,← add_assoc,trace_step,trace_step] at h
  refine ⟨n,Nat.find_min H (by omega),?_⟩
  rw [TransitGreen.at_cusp] at h
  exact h

theorem off_one (hu : u ∈ down) : turn u ≠ 1 := by
  intro h
  obtain ⟨n,rfl⟩ := turn_one_iff.mp h
  simp [down] at hu

theorem DownLift.breakpoint_deck (h : DownLift Y E) (i : Inverse lower lowerDomain Y) :
    ∃ (d z : ℂ), turn d = 1 ∧ z ∈ down ∧
      (∀ w ∈ down, E w + d ∈ region ∧ turn (coord (trace (E w + d))) = turn w) ∧
      trace (E (z+1) + d) ≠ trace (E z + d + 1) ∧
      Q (trace (E (z+1) + d)) = Q (trace (E z + d + 1)) := by
  obtain ⟨w,hw,hn⟩ := i.nonperiodic
  let z := conj w
  have hz : z ∈ down := down_conj.mpr hw
  have he : E (z+1) ≠ E z + 1 := by
    intro hh
    have H := congrArg turn hh
    rw [turn_shift,h.sheet _ (down_one hz),h.sheet _ hz] at H
    exact hn (by simpa [mirror,z] using congrArg (conj : ℂ → ℂ) H)
  obtain ⟨n,hne⟩ := distinguish he
  have hA := past (h.inside (down_one hz)) n
  have hB := past ((region_step _).mpr (h.inside hz)) n
  have helper (z : ℂ) (hz : z ∈ region) : horn (z-n) = horn z - n := by
    have hh := (period (z-n) n).2 (past hz n)
    rw [sub_add_cancel] at hh
    linear_combination -hh
  have hh : horn (E (z+1)-n) = horn (E z+1-n) := by
    rw [helper _ (h.inside (down_one hz)),helper _ ((region_step _).mpr (h.inside hz)),
      h.shift hz,HornNormalization.shift (h.inside hz)]
  obtain ⟨m,hm,hq⟩ := flip_at hA hB hh hne
  refine ⟨(m:ℂ)-n,z,turn_one_iff.mpr ⟨(m:ℤ)-n,by push_cast; rfl⟩,hz,?_,?_⟩
  · intro w hw
    have ht := (period (E w-n) m).1.mpr (past (h.inside hw) n)
    have hturn : turn (E w + ((m:ℂ)-n)) = turn (E w) := by
      rw [turn,turn,mul_add,Complex.exp_add]
      have h1 : turn ((m:ℂ)-n) = 1 := turn_one_iff.mpr ⟨(m:ℤ)-n,by push_cast; rfl⟩
      unfold turn at h1; rw [h1,mul_one]
    rw [show E w + ((m:ℂ)-n) = E w - n + m by ring] at hturn ⊢
    rw [← turn_horn,← semiconjugacy ht,hturn,semiconjugacy (h.inside hw),h.value _ hw]
    exact ⟨ht,rfl⟩
  · rw [show E (z+1) + ((m:ℂ)-n) = E (z+1) - n + m by ring,
      show E z + ((m:ℂ)-n) + 1 = E z + 1 - n + m by ring]
    exact ⟨hm,hq⟩

theorem DownLift.breakpoint (h : DownLift Y E) (i : Inverse lower lowerDomain Y) :
    ∃ (d z : ℂ), z ∈ down ∧
      (∀ w ∈ down, E w + d ∈ region ∧ turn (coord (trace (E w + d))) = turn w) ∧
      trace (E (z+1) + d) ≠ trace (E z + d + 1) ∧
      Q (trace (E (z+1) + d)) = Q (trace (E z + d + 1)) := by
  obtain ⟨d,z,_,h⟩ := h.breakpoint_deck i
  exact ⟨d,z,h⟩

end LeanLibrary.EscapePaths
