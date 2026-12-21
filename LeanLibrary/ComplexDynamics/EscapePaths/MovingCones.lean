module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeRead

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

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}

open LeanLibrary.ConicalChart
variable {ρ κ₀ : ℝ} {Λ : ℂ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel LeanLibrary.ChildLift
open LeanLibrary.ReflectedChild
variable {X₀ : ℂ → ℂ}

open LeanLibrary.PhysicalFlight LeanLibrary.FixedPointSplitting
variable {F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {R₁ : ℂ → ℝ}
variable {P₂ P₃ : ℂ × ℂ → ℂ}


structure PanelData (e : Calibration) (F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ)
    (A : ℂ → ℂ) (S : Set ℂ) (ρ L : ℝ) : Prop where
  joint : LogPanels U₁ X₁ Λ₁ Z₁ (fun t => |(A t)⁻¹.re|-e.loss+1) S e.rise
  chart : ∀ t ∈ S, SignedCone (F₀ t) (A t) (U₁ t) (X₁ t) (|(A t)⁻¹.re|-e.loss+1) e.rise
  tilt : ∀ t ∈ S, |(A t)⁻¹.im| ≤ ρ*|(A t)⁻¹.re| →
    SlantedLogs (U₁ t) (X₁ t) (Λ₁ t) (Z₁ t) (|(A t)⁻¹.re|-e.loss+1) e.rise ρ L

theorem Slanted.motion (h : Slanted e ρ L)
    (hp : FamilyReturn.Inputs F₀ Ω A S e.scale) (hs : SheetVertex.Sign s) :
    ∃ X₁ Λ₁ Z₁, PanelData e F₀ (SignedFatouSheet.inverse e.strip F₀ Ω A s)
      X₁ Λ₁ Z₁ A S ρ L := by
  let U := SignedFatouSheet.inverse e.strip F₀ Ω A s
  let R (t : ℂ) := |(A t)⁻¹.re|-e.loss+1
  have hh (t) (ht : t ∈ S) : ∃ X Λ Z, SignedCone (F₀ t) (A t) (U t) X (R t) e.rise ∧
      PanelLogs (U t) X Λ Z (R t) e.rise := by
    obtain ⟨X,hX⟩ := e.has_cone (hp.based _ ht) (hp.small ht) (hp.sectorial _ ht) hs
    obtain ⟨Λ,Z,hZ⟩ := hX.logarithms e.rise_nonneg
    exact ⟨X,Λ,Z,hX,hZ⟩
  choose! X₁ Λ₁ Z₁ hX hZ using hh
  refine ⟨_,_,_,calibrated_logs hp hs hX hZ,hX,fun t ht hr => ⟨hZ _ ht,h.pos,?_⟩⟩
  exact h.bound _ _ (hp.based _ ht) _ (hp.small ht) (hp.sectorial _ ht) _ hs hr
    _ _ (hZ _ ht).marked

theorem Slanted.stages (h : Slanted e ρ L) (f : ℕ → Stage e.selection d) :
    ∃ X Λ Z : ℕ → ℂ → ℂ → ℂ, ∀ n, (f n).Room →
      PanelData e ((f n).family ∘ (f n).angle) (f n).inverseFatou (X n) (Λ n) (Z n)
        (f n).angle (ball 0 (f n).width) ρ L := by
  have hh (n) (hn : (f n).Room) := h.motion hn.inputs
    (show SheetVertex.Sign (-1) from Or.inr rfl)
  choose! X Λ Z hz using hh
  exact ⟨X,Λ,Z,hz⟩

theorem Slanted.origins (h : Slanted e ρ L) (f : ℕ → Origin e.selection) :
    ∃ X Λ Z : ℕ → ℂ → ℂ → ℂ, ∀ n, (f n).Room →
      PanelData e ((f n).family ∘ (f n).angle) (f n).inverseFatou (X n) (Λ n) (Z n)
        (f n).angle (ball 0 (f n).width) ρ L := by
  have hh (n) (hn : (f n).Room) := h.motion hn.inputs
    (show SheetVertex.Sign 1 from Or.inl rfl)
  choose! X Λ Z hz using hh
  exact ⟨X,Λ,Z,hz⟩

end LeanLibrary.EscapePaths
