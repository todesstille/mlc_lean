module

public import LeanLibrary.ComplexDynamics.EscapePaths.AfterTurns

public import LeanLibrary.ComplexDynamics.QuadraticClock.Result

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

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

/-- Select the actual logarithm at the last distinct pair of iterates,
preserving the projection to the given sheet. -/
theorem Inverse.signed (i : Inverse lower lowerDomain Y) :
    ∃ E, DownLift Y E ∧ ∀ z ∈ down, trace (E (z+1)) = -Q (trace (E z)) := by
  obtain ⟨E,h⟩ := i.downLift
  obtain ⟨d,hd,hi,hq⟩ := h.second_deck i
  have he (z : ℂ) : turn (E z + d) = turn (E z) := by
    unfold turn at hd
    rw [turn,turn,mul_add,Complex.exp_add,hd,mul_one]
  refine ⟨fun z => E z+d,⟨fun z hz => (h.hol z hz).add analyticAt_const,
    fun _ hz => hi _ hz,fun z hz => (he z).trans (h.sheet z hz),?_⟩,hq⟩
  intro z hz
  rw [← semiconjugacy (hi _ hz),he,semiconjugacy (h.inside hz),h.value _ hz]

theorem DownLift.clock (h : DownLift Y E) :
    ∃ b : ℤ, ∀ z ∈ down, -trace (E z) ∈ basin ∧ coord (-trace (E z)) = z + b := by
  let f (z : ℂ) := horn (E z) - z
  have hf : ContinuousOn f down :=
    (HornNormalization.analytic.continuousOn.comp h.hol.continuousOn h.inside).sub continuousOn_id
  have he (z : ℂ) (hz : z ∈ down) : turn (f z) = 1 := by
    unfold f
    rw [turn,mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact h.value z hz
  have hu : -I ∈ down := by simp [down]
  obtain ⟨m,hm⟩ := turn_one_iff.mp (he _ hu)
  refine ⟨m+1,?_⟩
  intro z hz
  have hh := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn down_convex.isPreconnected
    ((continuousOn_const (c := kappa)).mul hf)
    (continuousOn_const (c := kappa*f (-I)))
    (fun z hz => Subtype.ext ((he z hz).trans (he _ hu).symm)) hu rfl hz
  have H : f z = m := (mul_left_cancel₀ kappa_size.2.2 hh).trans hm
  have ht : trace (E z) ∈ basin := h.inside hz
  have hq : Q (-trace (E z)) = Q (trace (E z)) := by simp [quadraticMap]
  have hb : -trace (E z) ∈ basin := (basin_invariant _).mp
    (by rw [hq]; exact (basin_invariant _).mpr ht)
  refine ⟨hb,?_⟩
  have ha := congrArg coord hq
  rw [abel hb,abel ht] at ha
  unfold f horn at H
  push_cast
  linear_combination H + ha

end LeanLibrary.EscapePaths
