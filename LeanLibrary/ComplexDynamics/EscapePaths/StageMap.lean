module

public import LeanLibrary.ComplexDynamics.EscapePaths.SignedEnds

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


/-- Analytic data propagated at each positive height of the actual
sequence of generated stages. -/
structure StageMap (f : ℕ → Stage o d) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) : Prop where
  sheet : Sheet F D
  disks : DisksAt F D 1
  connected : IsPreconnected D
  simple : ∀ v ∈ D, Two F v
  isolated : ∀ v ∈ D, v ≠ 0 → F v ≠ 0
  small : SmallEnds F D
  family : Family F D G
  matching : Matches f G
  reads : Reads F D G (fun n => (f n).escapingSet)

theorem Port.stage_map (h : Port F D Y U L s c A₀ X)
    (h₀ : StageMap f₂ F D G) (hp : StageLimit f₂ g S)
    (hc : StageLimit f₃ g₂ S₂) (hi : InvariantArc F D q σ) (hU : InletDecay U)
    (ha : PanelMap X (filledDomain F D Y U L s c) g₂)
    (hf : Family X (filledDomain F D Y U L s c) (extended f₃ G))
    (hm : Matches f₃ (extended f₃ G))
    (hr : Reads X (filledDomain F D Y U L s c) (extended f₃ G)
      (fun n => (f₃ n).escapingSet)) :
    StageMap f₃ X (component (filledDomain F D Y U L s c)) (extended f₃ G) := by
  have hn : deriv X 0 ≠ 0 := by rw [ha.seed.deriv_eq,normalized_unit hc.based]; exact one_ne_zero
  have hd : deriv F 0 ≠ 0 := by
    rw [(hp.transfer h₀.sheet h₀.family h₀.matching).1]; exact one_ne_zero
  have hv : component (filledDomain F D Y U L s c) ⊆ filledDomain F D Y U L s c :=
    connectedComponentIn_subset _ _
  exact ⟨h.sheet,h.disks h₀.sheet h₀.disks h₀.simple hi ha.op hn,
    isPreconnected_connectedComponentIn,h.two h₀.sheet h₀.simple hn,
    fun _ hx => ha.nonzero _ (hv hx),h.small h₀.sheet hd h₀.small hi hU,
    ⟨fun a _ hx => hf.analytic a _ (hv hx),fun a _ hx => hf.limit a _ (hv hx)⟩,
    hm,fun a _ hx => hr a _ (hv hx)⟩

end LeanLibrary.EscapePaths
