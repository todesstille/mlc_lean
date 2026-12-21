module

public import LeanLibrary.ComplexDynamics.PrimaryExitLimit.Principal

/-! PrimaryExitLimit — Limits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryExitLimit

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

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {S : Set ℂ} {F : ℂ → ℂ} {M : ℕ}

def alternative (d q : ℕ → ℕ) (M m : ℕ) :=
  ∀ j : ℕ, j+1 ≤ M → flips d q j m ∨
    j = 0 ∧ Tendsto (fun i => TransitWindow.factor (d i) 1 * (2^m * firstAngle (q i)))
      atTop (𝓝 0)

def rays (d : ℕ → ℕ) (u : ℕ → ℂ) (q : ℕ → ℕ) (m : ℕ) (P : ℕ → J → ℂ) :=
  ∀ᶠ i in atTop, ∀ s, ∃ a : ℝ, potential (plane (d i) (u i)) 0 < a ∧
    P i s = upperRay (plane (d i) (u i)) (labelAt (q i) m) a

theorem on_label (hr : rays d u q m P) :
    ∀ᶠ i in atTop, JuliaLevels.along (plane (d i) (u i)) (P i) := by
  filter_upwards [hr] with i hi
  intro k
  have hn : ‖labelAt (q i) m‖ = 1 := direction_norm _
  have hk : ‖squareIter k (labelAt (q i) m)‖ = 1 := by rw [squareIter,norm_pow,hn,one_pow]
  refine ⟨_,hk,fun s h => ?_⟩
  obtain ⟨a,ha,he⟩ := hi s
  dsimp only
  rw [quadratic_height,he,upper_height hn ha,upper_iterate hn ha]

theorem visible_slice (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hq : Tendsto q atTop atTop) (ha : alternative d q M m)
    (hr : rays d u q m P) (hs : Limit P S)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (H : Primary (d ∘ p) (u ∘ p) t F) :
    S ∩ visible t 1 M 1 1 ⊆ {z | z ∈ escaping t 1 ∧ F ((value t 1 z:ℝ):ℂ) = z} := by
  rintro z ⟨hz,k,hk,he,_⟩
  obtain ⟨b,hb⟩ := hs.attain z hz
  have hi := hr.mono (fun i h => h (b i))
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hk.1)
  | succ j =>
    rcases ha j hk.2 with hh|⟨rfl,hh⟩
    · exact False.elim (obstruction hd hu hq hh hb hi he)
    · refine ⟨he,?_⟩
      exact place H (α := fun i => 2^m * firstAngle (q (p i)))
        (hh.comp hp) (hb.comp hp) he (hp.eventually hi)

theorem no_limit (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hq : Tendsto q atTop atTop) (ha : alternative d q M m)
    (hr : rays d u q m P) (hs : Limit P S)
    (hc : ∀ᶠ i in atTop, Continuous (P i))
    (hw : Window d u P 1 M 1 1)
    (hg : Tendsto (fun i => TransitWindow.height (d i) (u i) 1 0) atTop (𝓝 0))
    (hx : w ∈ S) (h₁ : ready t 1 w) (h₂ : value t 1 w = 0) (hn : w ≠ 1/2)
    (ht : ∀ᶠ i in atTop, TransitWindow.height (d i) (u i) 1 (P i 1) = 1) : False := by
  obtain ⟨p,F,hp,H⟩ := BottcherWindow.extract hd hu (fun _ => norm_one (α := ℂ)) hg
  rcases hw.closure_or_point hd hu hs hc (on_label hr) with h|⟨x,_,h⟩
  · have hb := visible_slice hd hu hq ha hr hs hp.tendsto_atTop H
    exact hn (separated H h₁ h₂ (closure_mono hb (h hx)))
  · obtain ⟨l,y,hl,hy,hy'⟩ := hs.outer id tendsto_id (fun _ => 1)
    have he : y = w := (h ▸ hy : y ∈ ({x}:Set ℂ)).trans (h ▸ hx : w ∈ ({x}:Set ℂ)).symm
    subst y
    have hh := height_limit (hd.comp hl) (hu.comp hl) hy' h₁
    rw [h₂] at hh
    exact zero_ne_one (tendsto_nhds_unique hh
      (tendsto_const_nhds.congr' ((hl.eventually ht).mono fun _ e => e.symm)))

end LeanLibrary.PrimaryExitLimit
