module

public import LeanLibrary.ComplexDynamics.ExitAngle.Mark

/-! ExitAngle — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitAngle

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

theorem Lift.component (H : Lift S t k h F e) (hx : x ∈ S ∩ above t k h) :
    S ∩ above t k h ⊆ connectedComponentIn (escaping t k) x := by
  have hh : S ∩ above t k h ⊆ F '' half := by
    intro z hz
    refine ⟨((value t k z-h : ℝ) : ℂ),?_,H.position z hz⟩
    change 0 < (↑(value t k z - h) : ℂ).re
    rw [ofReal_re]; exact sub_pos.mpr hz.2.2
  exact hh.trans ((half_convex.isPreconnected.image F H.analytic.continuousOn).subset_connectedComponentIn
    (hh hx) H.carries.image_subset)

theorem Lift.unique_height (H : Lift S t k h F e) :
    InjOn (value t k) (S ∩ above t k h) := by
  intro x hx y hy he
  exact (H.position x hx).symm.trans (by rw [he]; exact H.position y hy)

theorem returns_angle (he : periodicDirection (n+1) e) (k : ℕ) :
    outAngle n k e = e := by
  unfold outAngle
  induction k with
  | zero => simp [squareIter]
  | succ k ih =>
    unfold squareIter at ih
    rw [Nat.mul_succ,squareIter,pow_add,pow_mul,ih]
    exact he.2

/-- For q-periodic rays, all finite levels see the same limiting angle.
With zero rescaled critical height this covers the whole escaping part. -/
theorem periodic_lift (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ i, periodicDirection (d i+1) (θ i)) (hθ : Tendsto θ atTop (𝓝 e))
    (hh : Tendsto (fun n => height (d n) (u n) k 0) atTop (𝓝 0))
    (hp : Limit P S) (hm : marked P d u θ) (hx : (S ∩ escaping t k).Nonempty) :
    ∃ G, Lift S t k 0 G e := by
  obtain ⟨G,v,hG,l,hl,hv⟩ := lift hd hu (fun n => (he n).1) hh hp hm hx
  have hv' : v = e := tendsto_nhds_unique hv
    ((hθ.comp hl.tendsto_atTop).congr fun i => (returns_angle (he (l i)) k).symm)
  exact ⟨G,hv' ▸ hG⟩

end LeanLibrary.ExitAngle
