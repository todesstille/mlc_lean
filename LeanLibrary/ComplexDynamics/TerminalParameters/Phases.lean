module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Result

/-! Detection of a parameter ray by connected sets of orbit relations. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalParameters

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}


open LeanLibrary.RayClock LeanLibrary.ClosedParameters LeanLibrary.FiniteRayCuts
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterLanding
open LeanLibrary.MandelbrotUniformization LeanLibrary.Tuning
variable {A : Set ℂ} {d : ℂ}

open LeanLibrary.CriticalCoordinate

/-- Synchronization and its delay may both vary with the parameter. -/
def captured (u c : ℂ) : Prop := ∃ z, marked c u z ∧ related c c z

def phases (u : ℂ) := {v : ℂ | ∃ i j : ℕ, squareIter i v = squareIter j u}

theorem countable_phases (u : ℂ) : (phases u).Countable := by
  unfold phases
  rw [ofPred_exists]
  refine countable_iUnion fun i => ?_
  rw [ofPred_exists]
  refine countable_iUnion fun j => ?_
  have h := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (show 0 < (2:ℕ)^i by positivity) (squareIter j u))
  simpa [Polynomial.IsRoot,sub_eq_zero,squareIter] using h.countable

theorem captured.escape (h : captured u c) : c ∈ escapingParameters := by
  obtain ⟨z,hz,he⟩ := h
  have ht : 0 < potential c z :=
    lt_of_le_of_lt (Polynomial.dynamicalGreen_nonneg (by simp) _) hz.1
  exact fun hc => (he.positive ht).ne' ((height_membership c).mpr hc)

theorem captured.phase (hc : captured u c) (hu : ‖u‖ = 1) : paramPhase c ∈ phases u := by
  obtain ⟨hv,ht,hr⟩ := phase_inverse hc.escape
  have hw : marked c (paramPhase c) c := by
    have hh := critical_on_ray hv ht
    rw [hr] at hh
    exact hh
  obtain ⟨z,hz,i,j,he⟩ := hc
  have hh {x y : ℂ} (hx : marked c y x) (k : ℕ) :
      potential c 0 < 2^k * potential c x := by
    refine hx.1.trans_le (le_mul_of_one_le_left ?_ (one_le_pow₀ (by norm_num)))
    exact Polynomial.dynamicalGreen_nonneg (by simp) _
  have h₁ := upper_iterate hv hw.1 i
  have h₂ := upper_iterate hu hz.1 j
  rw [hw.2] at h₁
  rw [hz.2] at h₂
  exact ⟨i,j,(separate (by simp [squareIter,norm_pow,hv]) (by simp [squareIter,norm_pow,hu])
    (hh hw i) (hh hz j) (h₁.symm.trans (he.trans h₂))).1⟩

theorem phase_constant (hs : IsPreconnected A) (hu : ‖u‖ = 1)
    (hc : ∀ c ∈ A, captured u c) (hd : d ∈ A) (hz : z ∈ A) : paramPhase z = paramPhase d := by
  have he : ContinuousOn paramPhase A := fun x hx =>
    (phase_continuous (hc x hx).escape).continuousWithinAt
  have hi := ((countable_phases u).image (fun v => ‖v-paramPhase d‖)).dense_compl ℝ
  by_contra hn
  obtain ⟨r,hr,hb⟩ := hi.exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  obtain ⟨s,hz,hes⟩ := hs.intermediate_value hd hz (he.sub continuousOn_const).norm
    (show r ∈ Icc ‖paramPhase d - paramPhase d‖ ‖paramPhase z - paramPhase d‖ from
      ⟨by simpa using hb.1.le,hb.2.le⟩)
  exact hr ⟨paramPhase s,(hc s hz).phase hu,hes⟩

end LeanLibrary.TerminalParameters
