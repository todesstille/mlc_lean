module

public import LeanLibrary.ComplexDynamics.PhysicalSeams.Multiplier

/-! PhysicalSeams — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSeams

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

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

open LeanLibrary.ShrinkingAccess LeanLibrary.HornContinuation LeanLibrary.HornCovering

variable {U : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.SeamLanding

theorem in_links (hp : p ≠ 0) (n : ℕ) (ha : 0 < a) (b : ℝ) :
    pairSet (row p (n+1)) (row p (n+2)) a b ⊆ range (link p n) ∪ range (link p (n+1)) := by
  rintro z (⟨r,hr,rfl⟩|hz)
  · exact Or.inl (reach hr.1 _ _)
  right
  rcases final_closure (row_step hp (n+1)).1 (half_pos ha) hz with h | ⟨r,hr,rfl⟩
  · exact ⟨1,(arc_one _ _).trans h.symm⟩
  obtain ⟨u,hu⟩ := reach ((half_pos ha).le.trans hr) (row p (n+2)) (node p (n+1))
  rw [(row_step hp (n+1)).1.same (real_half ((half_pos ha).trans_le hr))] at hu
  exact ⟨u,hu⟩

theorem pair_convergence (hp : p ≠ 0)
    (ht : TendstoUniformlyOn (link p) (fun _ => x) atTop univ) (ho : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ n in atTop, ∀ a b, 0 < a → pairSet (row p (n+1)) (row p (n+2)) a b ⊆ U := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx
  have hh : ∀ᶠ n in atTop, range (link p n) ⊆ U := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht r hr] with n hn
    rintro _ ⟨v,rfl⟩
    exact hu (mem_ball.mpr (by rw [dist_comm]; exact hn v (mem_univ v)))
  filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh] with n hn hn' a b ha
  exact (in_links hp n ha b).trans (union_subset hn hn')

/-- An interior limiting seam would capture entire periodic ray segments of
one full return length, in arbitrarily small neighborhoods of a repeller. -/
theorem capture (hp : 0 < p) (ht : Tendsto (tip p) atTop (𝓝 c)) (hc : c ≠ 0) :
    ∃ x ∈ basin, lavaurs (-1) x = x ∧ 1 < ‖deriv (lavaurs (-1)) x‖ ∧
      ∀ U : Set ℂ, IsOpen U → x ∈ U →
        ∀ᶠ k in atTop, ∀ᶠ v in (atTop : Filter ℕ) ×ˢ 𝓝 (-1:ℂ),
          PeriodicWindow.segment (k+2) p 1 2 U v.1 v.2 := by
  obtain ⟨x,hx,he,hd,hl⟩ := physical_repeller hp ht hc
  refine ⟨x,hx,he,hd,fun U ho hu => ?_⟩
  filter_upwards [pair_convergence hp.ne' hl ho hu] with k hk
  have hn := nonescaping (k+3)
  exact PeriodicWindow.uniform (by simp) hp.ne' (Nat.succ_pos _) hn.1 (stays_filled hn.2)
    ho zero_lt_one (by norm_num) (by norm_num) (common_limit hp.ne' (Nat.succ_pos _)
      zero_lt_one (row_spec p (k+1)) (row_spec p (k+2)) (hk 1 2 zero_lt_one))

end LeanLibrary.PhysicalSeams
