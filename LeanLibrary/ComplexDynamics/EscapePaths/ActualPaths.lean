module

public import LeanLibrary.ComplexDynamics.EscapePaths.ChildPaths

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

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


theorem OriginLimit.first_paths (h : OriginLimit f₅ F S)
    (hc : StageLimit (children f₅) g₂ S₂) (hr : CalibratedHeight e 1 ρ L)
    (hg : PinnedGate (children f₅) ρ) (hs : OffsetLimit (children f₅) c) :
    HasPaths (children f₅) := by
  obtain ⟨g,D,b,q,σ,hM,hi,hd,hH⟩ := h.links hr.1
  obtain ⟨Y,U,_,hu,ho,hx,hj,hp⟩ := h.transition hc hM hs
  have hn := (h.transfer hM.sheet hM.family hM.matching).1
  have hh := hc.inlet_for h.child_germ h.based hu
  exact hd.child (d := 0) hi hM.family (hn ▸ one_ne_zero) hM.small (f₅ 0).sign_direction
    hH hc hr hg hs (funext fun n => (f₅ n).escape) (h.fits hc hM) hh (inlet_decay hu)
    ho hx hj hp

theorem HasPaths.child (h : HasPaths f₂) (p : ∀ n, Parent (f₂ n) (f₃ n))
    (hf : StageLimit f₂ g S) (hc : StageLimit f₃ g₂ S₂)
    (hr : CalibratedHeight e (d+1) ρ L) (hg : PinnedGate f₃ ρ) (hs : OffsetLimit f₃ c) :
    HasPaths f₃ := by
  obtain ⟨F,D,G,b,C,hm⟩ := h
  obtain ⟨q,σ,hi,hd⟩ := hm.link hf
  obtain ⟨Y,U,_,hu,ho,hx,hj,hp⟩ := Parent.passage p hf hc hm.toStageMap hs
  have hn := (hf.transfer hm.sheet hm.family hm.matching).1
  have hh := hc.inlet_for (Parent.germ p hf) hf.based hu
  have ht : Fitting f₃ G := Parent.fits p hf hc hm.sheet hm.disks hm.family hm.matching
  exact hd.child hi hm.family (hn ▸ one_ne_zero) hm.small (f₂ 0).sign_direction hm.high
    hc hr hg hs (funext fun n => (p n).escape) ht hh (inlet_decay hu) ho hx hj hp

theorem OffsetLimit.along (h : OffsetLimit f₀ c) (hφ : Tendsto φ atTop atTop) :
    OffsetLimit (f₀ ∘ φ) c := by
  intro a
  have hu : Tendsto (fun p : ℕ × ℂ => (φ p.1,p.2)) (nearby a) (nearby a) :=
    (hφ.comp tendsto_fst).prodMk tendsto_snd
  simpa only [comp_def] using (h a).comp hu

end LeanLibrary.EscapePaths
