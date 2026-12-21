module

public import LeanLibrary.ComplexDynamics.ExteriorTower.Tower

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Result

/-! ExteriorTower — Detection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorTower

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

open LeanLibrary.LocalExteriorLift
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition
open LeanLibrary.PhysicalDiskTower LeanLibrary.HyperbolicComponents
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteCrossing
variable {W : List (ℂ × ℤ)} {T : List ℤ} {ang : ℕ → ℚ} {mH : ℕ → Set ℂ}
variable {roots : ℕ → ℂ} {words : ℕ → List ℤ} {Q : ℂ → ℂ} {i j : ℕ}
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency LeanLibrary.CardioidPortrait
open LeanLibrary.FixedCopyStart

def related (f : ℂ → ℂ) (V : Set ℂ) (x y : ℂ) :=
  ∃ i j : ℕ, (∀ a < i, f^[a] x ∈ V) ∧ (∀ b < j, f^[b] y ∈ V) ∧ f^[i] x = f^[j] y

theorem test {f : ℂ → ℂ} (e : Exterior f V E P) (h : related f V criticalValue y) :
    y ∈ E ↔ P := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  rw [← e.inv.orbit hj,← he,e.inv.orbit hi,e.mark]

def hit (F : ℂ → ℂ → ℂ) (Ω D : ℂ → Set ℂ) (r : ℝ) (u : ℂ) :=
  let v := chi F r u
  ∃ y ∈ D v, related (twist (F v) (turn v)) (source (Ω v) v) criticalValue y

theorem detected (h : Generated R Y r K W F Ω α D)
    (b : Settings d L R Y l μ C δ r K) (hp : p ∈ ball (0:ℂ) (targetR r))
    (hz : z ≠ 0) :
    ∃ G Γ, Sheet G Γ ∧ z ∈ Γ p ∧
      ∀ q, ∀ y ∈ Γ q, q ∈ ball (0:ℂ) (targetR r) ∧
        let v := chi F r q
        (y ∈ D v ↔ potential (param (gamma F r α q)) (G q y) ≠ 0) ∧
        (related (twist (F v) (turn v)) (source (Ω v) v) criticalValue y →
          (gamma F r α q ∉ baseSet ↔ potential (param (gamma F r α q)) (G q y) ≠ 0)) := by
  have hc := h.control b
  have hi := hc.model.inverse
  have hm := (inverse_data hi).1
  obtain ⟨G,Γ,hG,hw,he⟩ := hc.read _ (hm hp) z hz
  refine ⟨_,_,reparametrize hG isOpen_ball hi.analytic,⟨hp,hw⟩,?_⟩
  rintro q y ⟨hq,hy⟩
  have hx := (he _ y hy).2
  exact ⟨hq,hx,fun hrel => (test (hc.escape _ (hm hq)) hrel).symm.trans hx⟩

theorem exterior (h : Generated R Y r K W F Ω α D)
    (b : Settings d L R Y l μ C δ r K) (hp : p ∈ ball (0:ℂ) (targetR r))
    (he : hit F Ω D r p) : gamma F r α p ∉ baseSet := by
  have hc := h.control b
  obtain ⟨y,hy,hr⟩ := he
  exact (test (hc.escape _ ((inverse_data hc.model.inverse).1 hp)) hr).mp hy

end LeanLibrary.ExteriorTower
