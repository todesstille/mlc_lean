module

public import LeanLibrary.ComplexDynamics.RayClock.Order

/-! RayClock — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayClock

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

def related (c z w : ℂ) : Prop :=
  ∃ i j : ℕ, (quadraticMap c)^[i] z = (quadraticMap c)^[j] w

theorem related.power (he : related c z w) :
    ∃ i j : ℕ, 2^i * potential c z = 2^j * potential c w := by
  obtain ⟨i,j,h⟩ := he
  exact ⟨i,j,by rw [← quadratic_height,← quadratic_height,h]⟩

theorem related.positive (he : related c z w) (hw : 0 < potential c w) : 0 < potential c z := by
  obtain ⟨i,j,h⟩ := he.power
  exact pos_of_mul_pos_right (h.symm ▸ (show 0 < (2:ℝ)^j*potential c w by positivity))
    (by positivity)

theorem related.synchronize (he : related c z w) (hz : 0 < potential c z)
    (ht : potential c w = 2^q*potential c z) : meet c ((quadraticMap c)^[q] z) w := by
  obtain ⟨i,j,h⟩ := he
  have hh := congrArg (potential c) h
  rw [quadratic_height,quadratic_height,ht,← mul_assoc,← pow_add] at hh
  have hi : i = j+q := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_right_cancel₀ hz.ne' hh)
  subst i
  exact ⟨j,by rwa [← iterate_add_apply]⟩

/-- A common physical clock is forced by one height ratio. No shift
bound or continuity of the extra iteration indices is required. -/
theorem synchronize (hs : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hh : ∀ t ∈ S, 0 < potential c (f t)) (he : ∀ t ∈ S, related c (f t) (g t))
    (hx : x ∈ S) (ha : potential c (g x) = 2^q*potential c (f x)) :
    ∀ t ∈ S, meet c ((quadraticMap c)^[q] (f t)) (g t) := by
  let R (t : E) := potential c (g t) / potential c (f t)
  let A := Set.range (fun p : ℕ × ℕ => (2:ℝ)^p.1 / 2^p.2)
  have hc : ContinuousOn R S :=
    ((continuous_potential c).comp_continuousOn hg).div
      ((continuous_potential c).comp_continuousOn hf) (fun t ht => (hh t ht).ne')
  have hd : Dense Aᶜ := (countable_range _).dense_compl ℝ
  have hi (t : E) (ht : t ∈ S) : R t ∈ A := by
    obtain ⟨i,j,h⟩ := (he t ht).power
    exact ⟨(i,j),(div_eq_div_iff (by positivity) (hh t ht).ne').mpr
      (h.trans (mul_comm _ _))⟩
  have hl (s t : E) (hs' : s ∈ S) (ht : t ∈ S) : R s ≤ R t := by
    by_contra! h
    obtain ⟨a,hn,ha'⟩ := hd.exists_between h
    obtain ⟨b,hb,rfl⟩ := hs.intermediate_value ht hs' hc (Ioo_subset_Icc_self ha')
    exact hn (hi b hb)
  intro t ht
  apply (he t ht).synchronize (hh t ht)
  apply (div_eq_iff (hh t ht).ne').mp
  exact (le_antisymm (hl t x ht hx) (hl x t hx ht)).trans ((div_eq_iff (hh x hx).ne').mpr ha)

end LeanLibrary.RayClock
