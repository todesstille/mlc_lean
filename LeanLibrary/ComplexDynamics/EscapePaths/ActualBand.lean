module

public import LeanLibrary.ComplexDynamics.EscapePaths.StripMiddle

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


def Stage.span (f : Stage o d) (t : ℂ) := (f.flight t).re - o.loss

theorem Stage.early_of_inside (hr : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width)
    (hw : w ∈ insideBand (u₀.span t) 0) : u₀.Early t w := by
  obtain ⟨hl,hu⟩ := hw
  rw [span,(hr.forward ht).1] at hu
  refine ⟨hr,ht,?_⟩
  rw [add_re,one_re]; constructor <;> linarith

theorem Stage.abel_band (hr : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width)
    (hf : u₀.Fits t F) :
    AbelBand F (fun w => u₀.attracting (t,w)) (u₀.span t) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact (early_of_inside hr ht hw).analytic.comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id)
  · intro w hw
    exact mem_closedBall_zero_iff.mp ((hr.valid ht).size (early_of_inside hr ht hw).band)
  intro w hw hw'
  have he := early_of_inside hr ht hw
  exact (he.abel (early_of_inside hr ht hw')).trans
    (hf _ ((hr.valid ht).size he.band)).symm

theorem InletLimit.band (h : InletLimit f₀ U) (hf : Divergent (fun n => (f₀ n).toFrame))
    (hm : Fitting f₀ G) :
    PassageBand U (fun n => (f₀ n).attracting) G (fun n => (f₀ n).angle)
      (fun n => (f₀ n).span) := by
  refine ⟨h.family hf,Stage.angle_zero hf,?_,?_⟩
  · intro a
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Stage.long_flight hf a).eventually (eventually_ge_atTop (b+o.loss))]
      with p hp
    exact le_sub_iff_add_le.mpr hp
  intro a
  filter_upwards [Stage.eventually_room hf a,hm a] with p hp he
  exact Stage.abel_band hp.1 hp.2 he


def Origin.span (f : Origin o) (t : ℂ) := (f.flight t).re - o.loss

theorem Origin.early_of_inside (hr : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width)
    (hw : w ∈ insideBand (u₁.span t) 0) : u₁.Early t w := by
  obtain ⟨hl,hu⟩ := hw
  rw [span,(hr.forward ht).1] at hu
  refine ⟨hr,ht,?_⟩
  rw [add_re,one_re]; constructor <;> linarith

theorem Origin.abel_band (hr : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width)
    (hf : u₁.Fits t F) :
    AbelBand F (fun w => u₁.attracting (t,w)) (u₁.span t) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact (early_of_inside hr ht hw).analytic.comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id)
  · intro w hw
    exact mem_closedBall_zero_iff.mp ((hr.valid ht).size (early_of_inside hr ht hw).band)
  intro w hw hw'
  have he := early_of_inside hr ht hw
  exact (he.abel (early_of_inside hr ht hw')).trans
    (hf _ ((hr.valid ht).size he.band)).symm

theorem OriginInlet.band (h : OriginInlet f₄ U) (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (hm : OriginFitting f₄ G) :
    PassageBand U (fun n => (f₄ n).attracting) G (fun n => (f₄ n).angle)
      (fun n => (f₄ n).span) := by
  refine ⟨h.family hf,Origin.angle_zero hf,?_,?_⟩
  · intro a
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Origin.long_flight hf a).eventually (eventually_ge_atTop (b+o.loss))]
      with p hp
    exact le_sub_iff_add_le.mpr hp
  intro a
  filter_upwards [Origin.eventually_room hf a,hm a] with p hp he
  exact Origin.abel_band hp.1 hp.2 he

end LeanLibrary.EscapePaths
