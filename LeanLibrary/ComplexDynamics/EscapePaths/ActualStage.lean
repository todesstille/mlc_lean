module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageLimit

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

open TauCeti
variable {σ : J → J}

/-- The analytic extension only needs to agree at the germ. The
first derivative and the drift used in the outgoing sector are forced. -/
theorem StageLimit.transfer (h : StageLimit f₀ g S) (s : Sheet F D) (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)),
      G p.1 p.2 = (f₀ p.1).localAction p.2) :
    deriv F 0 = 1 ∧ Drift F (normalizedCoeff g) := by
  have hh := h.matching s b he
  exact ⟨hh.deriv_eq.trans (normalized_unit h.based),(normalized_drift h.based).congr hh.symm⟩

theorem StageLimit.crossing (h : StageLimit f₀ g S) (s : Sheet F D)
    (hd : DisksAt F D 1) (hj : IsJordanDomain D) (he : EndCharts F D)
    (hi : InvariantArc F D q σ) (hq : Injective q)
    (p : BoundaryLoop D b) (hg : Family F D G)
    (h₀ : ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)),
      G u.1 u.2 = (f₀ u.1).localAction u.2)
    (hr : FullRead D G (fun n => (f₀ n).escapingSet))
    (hw : TargetMotion (fun n => (f₀ n).escapingSet) (target ∘ b) W)
    (hm : Meets W W 0 1)
    (ht : Tracks F D G (fun n => (f₀ n).escapingSet) (b 0) W)
    (hu : ∀ a : ℂ, a = -1 ∨ a = 1 → ∃ U V, PassageLimit a U V G ∧
      OutSector F U V (normalizedCoeff g) ∧ InTransit a V D G) :
    ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f₀ n).phase B := by
  obtain ⟨hn,hc⟩ := h.transfer s hg h₀
  have hp : Perturbation F D (normalizedCoeff g) G (fun n => (f₀ n).escapingSet) b W := by
    refine ⟨hg,hr.reads hg,hw,hm,ht,?_⟩
    intro a ha
    obtain ⟨U,V,h₁,h₂,h₃⟩ := hu a ha
    exact ⟨U,V,h₁,h₂,h₃,hr.deep a⟩
  exact hp.jordan s hd hj hc (hn ▸ one_ne_zero) he hi hq p (Stage.physical h.large)

theorem supply_of_stages (o : Selection) (hd : 0 < d)
    (h : ∀ (f : ℕ → Stage o d) (g : ℂ → ℂ) (S : Set ℂ), StageLimit f g S →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f (φ n)).phase B) :
    Supply d := by
  by_contra hn
  obtain ⟨f,g,S,hf,hb⟩ := bad_limit o hd hn
  obtain ⟨φ,hφ,B,_,hc⟩ := h f g S hf
  obtain ⟨n,hc',hle⟩ := (hc.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    hφ.tendsto_atTop).eventually (eventually_ge_atTop B))).exists
  exact hb _ (crossing_mono hc' (by change B ≤ (φ n:ℝ) at hle; linarith))

end LeanLibrary.EscapePaths
