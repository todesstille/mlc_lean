module

public import LeanLibrary.ComplexDynamics.EscapePaths.ParentLimit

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

open LeanLibrary.LiftSeam LeanLibrary.ReturnHeights LeanLibrary.DigitChart LeanLibrary.DigitTime

/-- Choose calibrated operators once for the physical charts and the
passage estimates. All levels, labels and signs use the same choice. -/
theorem Calibration.settings (e : Calibration) :
    ∃ r K, Settings e.profile e.label e.restriction e.strip e.time 3 e.loss e.scale r K := by
  obtain ⟨ε,hε,hw⟩ := window_radius
  obtain ⟨a,ha⟩ := angle_radius
  let r := min a (min e.scale ε)
  have hr := shrink ha (show 0 < r by unfold r; exact lt_min ha.pos (lt_min e.pos hε))
    (min_le_left _ _)
  have hu : r/2 ≤ min e.scale ε := (half_le_self hr.pos.le).trans (min_le_right _ _)
  obtain ⟨K,hK⟩ := eventually_large hr.pos
  let k := max 2 (1+1/targetR r)
  refine ⟨r,max K k,e.valid.pick,by norm_num,hr,hu.trans (min_le_left ..),
    (ball_subset_ball (hu.trans (min_le_right ..))).trans hw,
    (le_max_left ..).trans (le_max_right K k),(le_max_right ..).trans (le_max_right K k),?_⟩
  intro m hm
  apply hK
  rw [← ofReal_intCast,norm_real,Real.norm_eq_abs]
  exact (le_max_left ..).trans_lt hm

def Calibration.selection (e : Calibration) : Selection :=
  ⟨e.profile,e.label,e.restriction,e.strip,e.time,3,e.loss,e.scale,
    e.settings.choose,e.settings.choose_spec.choose,e.settings.choose_spec.choose_spec⟩

theorem Canonical.exit_signed (b : Canonical e F U g) (h : Based F S)
    (hu : RegularOrbit.Reference F U)
    (ht : Tendsto (fun n => (a₀ n)⁻¹.re) atTop atTop)
    (hs : ∀ᶠ n in atTop, Based (P₀ n) (S₀ n) ∧ e.right (a₀ n))
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes P₀ a₀) z (F z))
    (hz : z ∈ outlet (1-e.loss)) (hs' : SheetVertex.Sign s) :
    Joint (fun n w => e.strip (P₀ n) (S₀ n) (a₀ n) s (w + (a₀ n)⁻¹)) z (g z) := by
  have hh := frames e.valid (Ω := S₀) (F := P₀) (a₀ := a₀) (i₀ := fun _ => s)
    (hs.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hs'⟩)
  have he := germ_moving h hu (C₀ := 1-e.loss) ⟨ht,Eventually.of_forall fun _ => by linarith⟩ hh hp
  obtain ⟨G,Z,m,_,hr,hm,hZ⟩ := he.repeller hp
  have hc : Canonical e F U G := ⟨hr,m,Z,hZ⟩
  rw [b.unique hc h.base hu hz]
  exact (hm z hz).limit


end LeanLibrary.EscapePaths
