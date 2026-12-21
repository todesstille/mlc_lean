module

public import LeanLibrary.ComplexDynamics.TransitWindow.Scale

/-! TransitWindow — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitWindow

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)
variable {x y z t w : ℂ} {m k : ℕ} {S : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.LiftedFamily

open LeanLibrary.JuliaPassage LeanLibrary.PathLimits
open LeanLibrary.RaySheet LeanLibrary.RayAgreement
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u : ℕ → ℂ} {A : J → ℂ} {c : ℂ}

open LeanLibrary.JuliaLevels

variable {m M i : ℕ} {a b : ℝ} {v : ℕ → ℂ}

/-- The three bounds in Proposition 3.5, with the errors allowed to
approach zero independently at the two ends. -/
structure Window (d : ℕ → ℕ) (u : ℕ → ℂ) (P : ℕ → J → ℂ) (m M : ℕ) (a b : ℝ) : Prop where
  lower : ∀ A < a, ∀ᶠ n in atTop, ∀ s, A ≤ height (d n) (u n) M (P n s)
  upper : ∀ B > b, ∀ᶠ n in atTop, ∀ s, height (d n) (u n) m (P n s) ≤ B
  deep : ∀ C, ∀ᶠ n in atTop, ∀ s, C ≤ height (d n) (u n) (M+1) (P n s)

def visible (t : ℂ) (m M : ℕ) (a b : ℝ) : Set ℂ :=
  {z | ∃ i ∈ Icc m M, z ∈ escaping t i ∧
    (i = M → a ≤ value t i z) ∧ (i = m → value t i z ≤ b)}

variable {s : ℕ → J}

theorem Window.stop (h : Window d u P m M a b) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto (fun n => P n (s n)) atTop (𝓝 z)) :
    ¬ready t (M+1) z := by
  intro hr
  have hh := height_limit hd hu hv hr
  have he := ge_of_tendsto hh ((h.deep (value t (M+1) z + 1)).mono fun i hi => hi (s i))
  exact (lt_add_one _).not_ge he

theorem Window.ends (h : Window d u P m M a b) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto (fun n => P n (s n)) atTop (𝓝 z))
    (he : z ∈ escaping t k) (hk : k ≤ M) :
    z ∈ visible t m M a b := by
  have hh := height_limit hd hu hv he.1
  have hl : m ≤ k := by
    by_contra! h'
    have h₁ := gap hd h' hh he.2
    obtain ⟨i,hi,hb⟩ := ((h₁.eventually (eventually_gt_atTop (b+1))).and
      (h.upper _ (lt_add_one b))).exists
    exact (hb (s i)).not_gt hi
  refine ⟨k,⟨hl,hk⟩,he,?_,?_⟩
  · rintro rfl
    exact le_of_forall_lt_imp_le_of_dense fun A hA =>
      ge_of_tendsto hh ((h.lower A hA).mono fun n hn => hn (s n))
  · rintro rfl
    exact le_of_forall_gt_imp_ge_of_dense fun B hB =>
      le_of_tendsto hh ((h.upper B hB).mono fun n hn => hn (s n))

theorem Window.classify (h : Window d u P m M a b) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hl : Limit P S) :
    S ⊆ tower t M ∪ visible t m M a b := by
  classical
  intro z hz
  obtain ⟨s,hv⟩ := hl.attain z hz
  have hh := h.stop hd hu hv
  unfold ready at hh
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  have hn : ∃ k, (lavaurs t)^[k] z ∉ basin := ⟨i,he⟩
  let k := Nat.find hn
  have hk : k ≤ M := (Nat.find_min' hn he).trans (Nat.le_of_lt_succ hi)
  have hr : ready t k z := fun j hj => by_contra fun h' => Nat.find_min hn hj h'
  by_cases hf : (lavaurs t)^[k] z ∈ K
  · refine Or.inl ⟨k,hk,hr,subset_closure hf,?_⟩
    rw [interior_basin]
    exact Nat.find_spec hn
  · have hp : 0 ≤ value t k z := Polynomial.dynamicalGreen_nonneg (by simp) _
    exact Or.inr (h.ends hd hu hv ⟨hr,hp.lt_of_ne (fun he' =>
      hf (potential_zero.mp he'.symm))⟩ hk)

end LeanLibrary.TransitWindow
