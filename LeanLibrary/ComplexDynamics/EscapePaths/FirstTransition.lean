module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstLower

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

theorem Port.first_stage (h : Port F D Y U L s c A₀ X)
    (h₀ : OriginMap f₅ F D G) (hp : OriginLimit f₅ g S)
    (hc : StageLimit (children f₅) g₂ S₂) (hi : InvariantArc F D q σ) (hU : InletDecay U)
    (ha : PanelMap X (filledDomain F D Y U L s c) g₂)
    (hf : Family X (filledDomain F D Y U L s c) (extended (children f₅) G))
    (hm : Matches (children f₅) (extended (children f₅) G))
    (hr : Reads X (filledDomain F D Y U L s c) (extended (children f₅) G)
      (fun n => ((children f₅) n).escapingSet)) :
    StageMap (children f₅) X (component (filledDomain F D Y U L s c)) (extended (children f₅) G) := by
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

/-- The first lower return uses the same transition hypotheses and
gives the same stage data as all subsequent returns. -/
theorem OriginLimit.transition (hp : OriginLimit f₅ g S)
    (hc : StageLimit (children f₅) g₂ S₂) (h₀ : OriginMap f₅ F D G)
    (hoff : OffsetLimit (children f₅) c) :
    ∃ Y U, Repeller g Y (1-e.loss) ∧ MarkedStrip.Parametrization g U ∧
      MovingOutlet (outValue Y) (outlet (-e.loss)) G (fun n => (f₅ n).escapingSet)
        (fun n => (children f₅ n).escapingSet) (fun n => (children f₅ n).repelling)
        (fun n => (children f₅ n).angle) (fun n => (children f₅ n).offset)
        (children f₅ 0).direction c ∧
      PassageCharts F D (outValue Y) (outValue U) (-e.loss) (normalizedCoeff g) ∧
      let V := filledDomain F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c
      let H := readMap F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c
      Rejects F D (outValue Y) (outlet (-e.loss)) V ((children f₅) 0).direction c ∧
      ∀ {b}, BoundaryLoop V b →
        Port F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c (normalizedCoeff g) H ∧
        StageMap (children f₅) H (component V) (extended (children f₅) G) ∧
        (((children f₅) 0).direction = 1 → EndCharts H (component V)) ∧
        (((children f₅) 0).direction = -1 → EndCharts (mirror H) (flip (component V))) := by
  obtain ⟨Y,U,hY,hU,hout,hm,hr,ha,hf,he,hg,hj⟩ :=
    hp.lower hc h₀ hoff
  obtain ⟨hD,hF⟩ := hp.disk h₀.sheet h₀.disks h₀.family h₀.matching
  obtain ⟨hu,hd⟩ := hp.transfer h₀.sheet h₀.family h₀.matching
  obtain ⟨q,hq,_⟩ := hp.arc h₀.sheet h₀.disks h₀.family h₀.matching
  have ht : OutletLimit (children f₅) (outValue Y) := fun a => (hm.chart a).limit
  have hback := hc.outgoing_back hp.child_germ hp.based ht
  have hx := calibrated_charts (e := e) hY hU hD hF h₀.sheet hd hout hback
  refine ⟨Y,U,hY,hU,hm,hx,hj,?_⟩
  intro b hb
  have hs := hx.sheet ((children f₅) 0).sign_direction ha (fun _ _ h' => hr.single h') hb
  have hP : Port F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c
      (normalizedCoeff g) (readMap F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c) :=
    ⟨hx,((children f₅) 0).sign_direction,hs,fun _ _ h' => hr.single h'⟩
  exact ⟨hP,hP.first_stage h₀ hp hc hq (inlet_decay hU) ha hf he hg,
    hP.ends h₀.sheet (hu ▸ one_ne_zero) h₀.small hq (inlet_decay hU)⟩

end LeanLibrary.EscapePaths
