module

public import LeanLibrary.ComplexDynamics.JointTransit.Holomorphic

/-! JointTransit — Domains. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JointTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

def visit (k : ℕ) (t : ℂ) := (lavaurs t)^[k] 0

def domain (k : ℕ) := {t : ℂ | ∀ i < k, visit i t ∈ basin}

def physical (k n : ℕ) (t : ℂ) := (quadraticMap (plane n t))^[k*(n+1)] 0

theorem initial (t : ℂ) : t ∈ domain 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact incoming_iff.mp ⟨0,origin⟩

theorem successor (k : ℕ) :
    domain (k+1) = domain k ∩ (visit k ⁻¹' basin) := by
  ext t
  exact ⟨fun h => ⟨fun _ hi => h _ (by omega),h k (by omega)⟩,
    fun h i hi => (lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h.1 i) (fun he => he.symm ▸ (show visit k t ∈ basin from h.2))⟩

theorem tracked (ht : t ∈ domain k) : Visits t k (visit k t) := by
  induction k with
  | zero => exact Visits.start
  | succ k ih =>
    rw [successor] at ht
    have hh := Visits.step (ih ht.1) (represents (show visit k t ∈ basin from ht.2))
    rw [visit,iterate_succ_apply']
    exact hh

theorem convergence (ht : t ∈ domain k) :
    Tendsto (fun p : ℕ × ℂ => physical k p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (visit k t)) :=
  joint (f := physical k) (fun _ hu => repeated hu (tracked ht))

theorem uniform (k : ℕ) : TendstoLocallyUniformlyOn (physical k) (visit k) atTop (domain k) :=
  local_uniform fun _ ht => convergence ht

theorem height_uniform (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n t => 2^(k*(n+1)) * parameterHeight (plane n t))
      (fun t => 2*potential (1/4) (visit k t)) atTop (domain k) :=
  local_uniform fun _ ht => joint (f := fun n t => 2^(k*(n+1)) * parameterHeight (plane n t))
    (fun _ hu => potential_limit hu (tracked ht))

end LeanLibrary.JointTransit
