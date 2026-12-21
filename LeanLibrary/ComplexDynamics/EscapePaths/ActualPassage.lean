module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageMap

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


def ChildOutlet (f : ℕ → Stage e.selection d) (f' : ℕ → Stage e.selection (d+1))
    (G : ℕ → ℂ × ℂ → ℂ) (Y : ℂ → ℂ) (c : ℂ) :=
  MovingOutlet Y (outlet (-e.loss)) G (fun n => (f n).escapingSet)
    (fun n => (f' n).escapingSet) (fun n => (f' n).repelling) (fun n => (f' n).angle)
    (fun n => (f' n).offset) (f' 0).direction c

/-- All analytic conclusions on an actual child as soon as the external
loop has been supplied. The same coordinates are retained for subsequent
finite inverse charts and moving paths. -/
theorem Parent.passage (h : ∀ n, Parent (f₂ n) (f₃ n))
    (hp : StageLimit f₂ g S) (hc : StageLimit f₃ g₂ S₂)
    (h₀ : StageMap f₂ F D G) (hoff : OffsetLimit f₃ c) :
    ∃ Y U, Repeller g Y (1-e.loss) ∧ MarkedStrip.Parametrization g U ∧
      ChildOutlet f₂ f₃ G (outValue Y) c ∧
      PassageCharts F D (outValue Y) (outValue U) (-e.loss) (normalizedCoeff g) ∧
      let V := filledDomain F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c
      let H := readMap F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c
      Rejects F D (outValue Y) (outlet (-e.loss)) V (f₃ 0).direction c ∧
      ∀ {b}, BoundaryLoop V b →
        Port F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c (normalizedCoeff g) H ∧
        StageMap f₃ H (component V) (extended f₃ G) ∧
        ((f₃ 0).direction = 1 → EndCharts H (component V)) ∧
        ((f₃ 0).direction = -1 → EndCharts (mirror H) (flip (component V))) := by
  obtain ⟨Y,U,hY,hU,hout,hm,hr,ha,hf,he,hg,hj⟩ :=
    Parent.surface h hp hc h₀.sheet h₀.disks h₀.family h₀.matching h₀.reads hoff
  obtain ⟨hD,hF⟩ := hp.disk h₀.sheet h₀.disks h₀.family h₀.matching
  obtain ⟨hu,hd⟩ := hp.transfer h₀.sheet h₀.family h₀.matching
  obtain ⟨q,hq,_⟩ := hp.arc h₀.sheet h₀.disks h₀.family h₀.matching
  have ht : OutletLimit f₃ (outValue Y) := fun a => (hm.chart a).limit
  have hback := hc.outgoing_back (Parent.germ h hp) hp.based ht
  have hx := calibrated_charts (e := e) hY hU hD hF h₀.sheet hd hout hback
  refine ⟨Y,U,hY,hU,hm,hx,hj,?_⟩
  intro b hb
  have hs := hx.sheet (f₃ 0).sign_direction ha (fun _ _ h' => hr.single h') hb
  have hP : Port F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c
      (normalizedCoeff g) (readMap F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c) :=
    ⟨hx,(f₃ 0).sign_direction,hs,fun _ _ h' => hr.single h'⟩
  exact ⟨hP,hP.stage_map h₀ hp hc hq (inlet_decay hU) ha hf he hg,
    hP.ends h₀.sheet (hu ▸ one_ne_zero) h₀.small hq (inlet_decay hU)⟩

end LeanLibrary.EscapePaths
