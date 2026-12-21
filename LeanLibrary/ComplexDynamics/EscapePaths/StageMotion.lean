module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletRead

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}

open LeanLibrary.OutgoingRigidity LeanLibrary.SignedFatouSheet


def OffsetLimit (f : ℕ → Stage o d) (c : ℂ) :=
  ∀ a : ℂ, Tendsto (fun p : ℕ × ℂ => (f p.1).offset p.2) (nearby a) (𝓝 c)

def OutletLimit (f : ℕ → Stage o d) (U : ℂ → ℂ) :=
  ∀ a : ℂ, ∀ w ∈ outlet (-o.loss),
    Tendsto (fun p : ℕ × ℂ × ℂ => (f p.1).repelling p.2)
      (atTop ×ˢ 𝓝 (a,w)) (𝓝 (U w))

theorem StageLimit.outlet_motion (h : StageLimit f₀ g S) (hoff : OffsetLimit f₀ c)
    (hu : IsOpen (outlet (-o.loss))) (hc : AnalyticOnNhd ℂ U (outlet (-o.loss)))
    (hi : InjOn U (outlet (-o.loss))) (ht : OutletLimit f₀ U)
    (hm : ∀ w ∈ outlet (-o.loss), ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),U w),
      G p.1 p.2 = (f₀ p.1).parentMap p.2) :
    MovingOutlet U (outlet (-o.loss)) G (fun n => (f₀ n).parentExternal)
      (fun n => (f₀ n).escapingSet) (fun n => (f₀ n).repelling) (fun n => (f₀ n).angle)
      (fun n => (f₀ n).offset) (f₀ 0).direction c := by
  refine ⟨(f₀ 0).sign_direction,Stage.angle_zero h.large,fun a =>
    (Stage.angle_analytic h.large a).mono fun _ hp => hp.1,hoff,
    fun a => (Stage.angle_analytic h.large a).mono fun _ hp => hp.2,hu,hc,hi,
    fun a => ⟨fun w hw => (Stage.placed h.large a hw).mono fun _ hp => hp.analytic,ht a⟩,?_,?_⟩
  · intro a w hw hw'
    have h₁ : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1,p.2.2+1))
        (atTop ×ˢ 𝓝 (a,w)) (atTop ×ˢ 𝓝 (a,w+1)) :=
      tendsto_fst.prodMk ((continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.add_const 1).tendsto).comp tendsto_snd)
    have h₂ : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
      tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
    have he := tendsto_fst.prodMk
      (((Stage.angle_zero h.large a).comp h₂).prodMk_nhds (ht a w hw))
    filter_upwards [Stage.placed h.large a hw,h₁.eventually (Stage.placed h.large a hw'),
      he.eventually (hm _ hw)] with p hp hv heq
    exact (hp.abel hv).trans heq.symm
  intro a w hw
  filter_upwards [Stage.placed h.large a hw] with p hp hh
  rw [← h.orientation p.1]
  exact hp.read.mp hh

end LeanLibrary.EscapePaths
