module

public import LeanLibrary.ComplexDynamics.ExitAngle.Outgoing

/-! ExitAngle — Mark. -/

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

/-- Only use the ray label when a sample has crossed the critical level. -/
def marked (P : ℕ → J → ℂ) (d : ℕ → ℕ) (u θ : ℕ → ℂ) : Prop :=
  ∀ᶠ n in atTop, ∀ s, potential (plane (d n) (u n)) 0 <
    potential (plane (d n) (u n)) (P n s) →
    P n s = upperRay (plane (d n) (u n)) (θ n) (potential (plane (d n) (u n)) (P n s))

def above (t : ℂ) (k : ℕ) (h : ℝ) :=
  {z | ready t k z ∧ h < value t k z}

structure Lift (S : Set ℂ) (t : ℂ) (k : ℕ) (h : ℝ) (F : ℂ → ℂ) (e : ℂ) : Prop where
  unit : ‖e‖ = 1
  analytic : AnalyticOnNhd ℂ F half
  position : ∀ z ∈ S ∩ above t k h, F ((value t k z - h : ℝ) : ℂ) = z
  carries : MapsTo F half (escaping t k)
  potential : ∀ w ∈ half, value t k (F w) = h + w.re
  angle : ∀ a : ℝ, 0 < a → (lavaurs t)^[k] (F a) = upperRay (1/4) e (h+a)

theorem position {l : ℕ → ℕ} (H : Profile (d ∘ l) (u ∘ l) (θ ∘ l) k t h F)
    (hl : Tendsto l atTop atTop) (hp : Limit P S) (hm : marked P d u θ)
    (hx : x ∈ S ∩ above t k h) : F ((value t k x - h : ℝ) : ℂ) = x := by
  obtain ⟨s,hs⟩ := hp.attain x hx.1
  exact H.place (hs.comp hl) hx.2.1 hx.2.2
    ((hl.eventually hm).mono fun n hn => hn (s (l n)))

theorem lift (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ i, ‖θ i‖ = 1) (hh : Tendsto (fun n => height (d n) (u n) k 0) atTop (𝓝 h))
    (hp : Limit P S) (hm : marked P d u θ) (hx : (S ∩ above t k h).Nonempty) :
    ∃ (F : ℂ → ℂ) (e : ℂ), Lift S t k h F e ∧
      ∃ l : ℕ → ℕ, StrictMono l ∧
        Tendsto (fun n => outAngle (d (l n)) k (θ (l n))) atTop (𝓝 e) := by
  obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract hd hu he hh
  obtain ⟨e,he',s,hs,hθ⟩ := angle_subseq hG
  obtain ⟨x,hx⟩ := hx
  have hw : ((value t k x - h : ℝ) : ℂ) ∈ half := by
    change 0 < (↑(value t k x - h) : ℂ).re
    rw [ofReal_re]; exact sub_pos.mpr hx.2.2
  have hr : ready t k (G ((value t k x - h : ℝ) : ℂ)) := by
    rw [position hG hl.tendsto_atTop hp hm hx]
    exact hx.2.1
  obtain ⟨ha,hv⟩ := hG.carries hw hr
  exact ⟨G,e,⟨he',hG.analytic,fun _ hz => position hG hl.tendsto_atTop hp hm hz,ha,hv,
    fun _ hb => outgoing (subprofile hG hs.tendsto_atTop) hr hw hθ hb⟩,l ∘ s,hl.comp hs,hθ⟩

end LeanLibrary.ExitAngle
