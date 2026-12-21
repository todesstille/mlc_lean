module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Cluster

/-! LavaursBoundary — Collapse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

theorem span_aux (H : Profile d u θ k t 0 F) (hs : Sheet t k F)
    (hc : ∀ i, Continuous (W i)) (hw : ∀ i s, W i s ∈ half)
    (hi : ∀ i s, (W i s).im = (W i 0).im)
    (he : ∀ l : ℕ → ℕ, Tendsto l atTop atTop → ∀ s : ℕ → J,
      ∀ z ∈ half, ¬ Tendsto (fun n => W (l n) (s n)) atTop (𝓝 z))
    (ha : 0 < a) : ∃ i, dist (F (W i 0)) (F (W i 1)) < a := by
  obtain ⟨l,P,hl,hp,hu,hb⟩ := shadow H hc hw hi
  have hm (i : ℕ) (s : J) : P i s ∈ closedBall (0:ℂ) 5 := by
    have hh := dist_triangle (P i s) (F (W i s)) 0
    rw [mem_closedBall]
    rw [dist_zero_right (F (W i s))] at hh
    have h₀ : 1 / ((i:ℝ)+1) ≤ 1 := div_le_self (by norm_num) (by simp)
    linarith [hb i s,short (stays_filled (hs.inside (hw i s)))]
  have move {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) {s : ℕ → J} {z : ℂ}
      (hv : Tendsto (fun i => P (g i) (s i)) atTop (𝓝 z)) :
      Tendsto (fun i => F (W (g i) (s i))) atTop (𝓝 z) :=
    hv.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hg) (fun _ => dist_nonneg)
      (fun i => (hb (g i) _).le))
  obtain ⟨f,S,hf,_,hS⟩ := PathLimits.select (isCompact_closedBall _ _) hp hm
  obtain ⟨g,x,hg,hx,h₀⟩ := hS.outer id tendsto_id (fun _ => 0)
  have hc' : S = {x} := by
    refine local_collapse (k := k) (H.times.comp (hl.comp hf)) (H.phases.comp (hl.comp hf))
      hS (Eventually.of_forall fun _ => hp _) (Eventually.of_forall fun _ => hu _)
      hx univ_mem ?_
    intro z hz
    obtain ⟨s,hz'⟩ := hS.attain z hz.1
    exact hs.classify (fun i => hw (f i) (s i)) (move hf (s := s) hz') (he f hf s)
  obtain ⟨m,y,hm',hy,h₁⟩ := hS.outer g hg (fun _ => 1)
  have hxy : y = x := mem_singleton_iff.mp (hc' ▸ hy : y ∈ ({x} : Set ℂ))
  subst y
  have h₀' := move (hf.comp (hg.comp hm')) (s := fun _ => 0) (h₀.comp hm')
  have h₁' := move (hf.comp (hg.comp hm')) (s := fun _ => 1) h₁
  obtain ⟨i,hii⟩ := ((h₀'.dist h₁').eventually (gt_mem_nhds (by simpa using ha :
    dist x x < a))).exists
  exact ⟨_,hii⟩

/-- Horizontal arcs have small image as soon as the whole arc avoids
one fixed compact subset of the half-plane. -/
theorem span_bound (H : Profile d u θ k t 0 F) (hs : Sheet t k F) (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ A : J → ℂ, Continuous A → (∀ s, A s ∈ half) →
      (∀ s, (A s).im = (A 0).im) → (∀ s, (A s).re < 1 / B ∨ B < ‖A s‖) →
      dist (F (A 0)) (F (A 1)) < a := by
  by_contra! h
  choose W hc hw hi hx hb using fun i : ℕ => h ((i:ℝ)+1) (by simp)
  have he (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (s : ℕ → J) (z : ℂ)
      (hz : z ∈ half) (hv : Tendsto (fun n => W (l n) (s n)) atTop (𝓝 z)) : False := by
    have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hl
    have h₀ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hl).eventually_lt
      (continuous_re.continuousAt.tendsto.comp hv) (show 0 < z.re from hz)
    have h₁ := hv.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨i,h₁,h₂,h₃⟩ := (h₀.and (h₁.and
      (hu.eventually (eventually_ge_atTop (‖z‖+1))))).exists
    rcases hx (l i) (s i) with h|h
    · exact h₁.not_ge h.le
    · exact h.not_ge ((le_trans (le_of_lt h₂) h₃).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨i,hi'⟩ := span_aux H hs hc hw hi he ha
  exact hi'.not_ge (hb i)

end LeanLibrary.LavaursBoundary
