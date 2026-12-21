module

public import LeanLibrary.ComplexDynamics.PrimaryRotationSize.Lower

/-! PrimaryRotationSize — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryRotationSize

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

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily


open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalSatelliteChains LeanLibrary.RotationTree LeanLibrary.SatelliteTower
open LeanLibrary.PrimaryCubicUpper LeanLibrary.RotationInverse
variable {x y : ℂ} {V : Set ℂ}

theorem single_lower (hp : 1 < p) :
    ∃ c > (0:ℝ), ∀ x, param x = plane p 0 → ∀ V, BoundedLimb x V → c/(p:ℝ)^2 < diam V := by
  obtain ⟨K,hK,hh⟩ := BoundedTransfer.transfer
  obtain ⟨D,hD,_⟩ := (model hp (x := angle p 0) rfl).1
  have hd := positive hp hD
  have hk : 0 < K := by linarith
  refine ⟨diam D / K / 2,by positivity,?_⟩
  intro x hx V hV
  have hw := TruncatedWake.primary hp
  have ht := two hp
  rw [← hx] at hw ht
  have he := hh hw ht hV (show param (angle p 0) = param x from hx.symm) hD
  refine lt_of_le_of_lt (div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast hp.le : (1:ℝ) ≤ p))) ?_
  exact (half_lt_self (by positivity : 0 < diam D / K)).trans_le ((div_le_iff₀' hk).mpr he)

theorem lower : ∃ c > (0:ℝ), ∀ p : ℕ, 1 < p →
    ∀ x, param x = plane p 0 → ∀ V, BoundedLimb x V → c/(p:ℝ)^2 < diam V := by
  obtain ⟨c,hc,h⟩ := large_lower
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hl (k : ℕ) : ∃ b > (0:ℝ), ∀ p : ℕ, 1 < p → p < k →
      ∀ x, param x = plane p 0 → ∀ V, BoundedLimb x V → b/(p:ℝ)^2 < diam V := by
    induction k with
    | zero => exact ⟨1,one_pos,fun _ _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
    | succ k ih =>
      obtain ⟨b,hb,hb'⟩ := ih
      by_cases hk : 1 < k
      · obtain ⟨e,he,he'⟩ := single_lower hk
        refine ⟨min b e,lt_min hb he,?_⟩
        intro p hp hp' x hx V hV
        rcases (Nat.le_of_lt_succ hp').eq_or_lt with rfl|hs
        · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
            (he' x hx V hV)
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (hb' p hp hs x hx V hV)
      exact ⟨b,hb,fun p hp hp' => hb' p hp (by omega)⟩
  obtain ⟨b,hb,hb'⟩ := hl N
  refine ⟨min b c,lt_min hb hc,?_⟩
  intro p hp x hx V hV
  rcases lt_or_ge p N with h'|h'
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (hb' p hp h' x hx V hV)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    (hN p h' x hx V hV)

/-- The two-sided 1/q estimate for every lift of every primary root.
The same constant works for both inequalities and for all q ≥ 2. -/
theorem unit_fraction :
    ∃ C : ℝ, 1 < C ∧ ∀ p : ℕ, 1 < p → ∀ x, param x = plane p 0 →
      (∃! V, BoundedLimb x V) ∧ ∀ V, BoundedLimb x V →
        C⁻¹/(p:ℝ)^2 < diam V ∧ diam V < C/(p:ℝ)^2 := by
  obtain ⟨c,hc,hl⟩ := lower
  obtain ⟨A,hA,hu⟩ := upper
  let C := 1+c⁻¹+A
  have hc' := inv_pos.mpr hc
  have hC : 1 < C := by unfold C;linarith
  refine ⟨C,hC,fun p hp x hx => ⟨(model hp hx).1,fun V hV => ?_⟩⟩
  have hh : 0 < p := by omega
  have he : C⁻¹ < c := (inv_lt_comm₀ (by unfold C;positivity) hc).mpr (by unfold C;linarith)
  exact ⟨(div_lt_div_of_pos_right he (by positivity)).trans (hl _ hp _ hx _ hV),
    (hu _ hp _ hx _ hV).trans_lt (div_lt_div_of_pos_right (by unfold C;linarith) (by positivity))⟩

end LeanLibrary.PrimaryRotationSize
