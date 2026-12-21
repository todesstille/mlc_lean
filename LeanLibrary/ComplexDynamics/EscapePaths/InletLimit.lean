module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualOutlet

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

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}


def Stage.attracting (f : Stage o d) (p : ℂ × ℂ) :=
  turn (f.angle p.1) * f.inverseFatou p.1 (p.2+1) / criticalValue

def InletLimit (f : ℕ → Stage o d) (U : ℂ → ℂ) :=
  ∀ a w : ℂ, 0 < w.re →
    Tendsto (fun p : ℕ × ℂ × ℂ => (f p.1).attracting p.2)
      (atTop ×ˢ 𝓝 (a,w)) (𝓝 (U w))

theorem Calibration.inlet (e : Calibration) (h : Based F S)
    (hu : RegularOrbit.Reference F U)
    (ht : Tendsto (fun n => (a₀ n)⁻¹.re) atTop atTop)
    (hs : ∀ᶠ n in atTop, Based (P₀ n) (S₀ n) ∧ e.right (a₀ n))
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes P₀ a₀) z (F z))
    (hz : 1 < z.re) (hs' : SheetVertex.Sign s) :
    Joint (fun n => e.strip (P₀ n) (S₀ n) (a₀ n) s) z (U z) := by
  have hh := frames e.valid (Ω := S₀) (F := P₀) (a₀ := a₀) (i₀ := fun _ => s)
    (hs.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hs'⟩)
  have he : Tendsto (fun n => (a₀ n)⁻¹.re-e.loss+1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b+e.loss))] with i hi
    linarith
  exact PetalLimit.interior_limit (germ_samples h hu he hh hp) hz

theorem mirror_param (h : MarkedStrip.Parametrization (mirror F) g) :
    MarkedStrip.Parametrization F (mirror g) := by
  have hm (w) (hw : w ∈ AttractingSector.target) :
      conj w ∈ AttractingSector.target := hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    have hh := (h.analytic _ (hm w hw)).star_star
    change AnalyticAt ℂ (mirror g) (conj (conj w)) at hh
    rwa [starRingEnd_self_apply] at hh
  · intro z hz w hw he
    exact (starRingEnd ℂ).injective (h.injective (hm _ hz) (hm _ hw)
      ((starRingEnd ℂ).injective he))
  · simp [mirror,h.marked,ReflectedLift.value_real]
  · intro w hw
    simpa only [mirror,starRingEnd_self_apply,map_add,map_one] using
      congrArg (conj : ℂ → ℂ) (h.add _ (hm w hw))
  · intro φ hφ w hw
    have hu := h.domain (mirror_represents hφ) (hm w hw)
    rw [← mirror_image] at hu
    exact hu
  · intro w hw
    simpa [mirror] using h.small _ (hm w hw)
  intro w hw
  simpa [mirror] using h.ends _ (hm w hw)

end LeanLibrary.EscapePaths
