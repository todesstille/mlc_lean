module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Iterates

/-! JuliaPassage — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JuliaPassage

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
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u v w : ℕ → ℂ} {x y z : ℂ}
variable {R B : ℝ} {j : ℕ} {S : Set ℂ}

/-- Julia-set case of Kapiamba (v1), Lemma 3.4. Only upper compact
convergence to J and pointwise attainability on the connected set S
are required. The single-angle hypothesis is used on each fixed iterate
only above the critical level. -/
theorem collapse (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hp : near P (frontier K)) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ho : ∀ m : ℕ, ∀ᶠ n in atTop, oneAngle (plane (d n) (u n))
      (fun r => (quadraticMap (plane (d n) (u n)))^[m] (P n r)))
    (hs : IsPreconnected S) (hi : S ⊆ frontier K)
    (ht : ∀ y ∈ S, ∃ t : ℕ → J, Tendsto (fun n => P n (t n)) atTop (𝓝 y)) :
    S.Subsingleton := by
  by_contra hn
  obtain ⟨m,⟨y,hy,hy'⟩,z,hz,hz'⟩ := CuspSeparation.opposite hs hi
    (Set.not_subsingleton_iff.mp hn)
  obtain ⟨s,h₀⟩ := ht y hy
  obtain ⟨t,h₁⟩ := ht z hz
  have : PathConnectedSpace J :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0:ℝ) 1).isPathConnected
      ⟨0,left_mem_Icc.mpr zero_le_one⟩)
  let g (n : ℕ) := PathConnectedSpace.somePath (s n) (t n)
  have he := to_cusp hd hu
  have hn' := hp.map he m (fun n => g n)
  refine no_cross hd hu hn' ?_ ?_ ?_ (julia_image (hi hy) m) hy'
    ?_ (julia_image (hi hz) m) hz'
  · filter_upwards [hc] with i h
    exact ((differentiable_quadraticMap _).continuous.iterate m).comp
      (h.comp (g i).continuous)
  · filter_upwards [ho m] with i h
    exact reparametrize h (g i)
  · simpa only [Path.source,g] using (fixed_steps he h₀ m)
  · simpa only [Path.target,g] using (fixed_steps he h₁ m)

end LeanLibrary.JuliaPassage
