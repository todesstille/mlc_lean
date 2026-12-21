module

public import LeanLibrary.ComplexDynamics.EscapePaths.BoundarySupply

public import LeanLibrary.ComplexDynamics.ExteriorTower.Result
public import LeanLibrary.ComplexDynamics.RotationOutlet.Result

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

/-- One selection of the normalized operators for the whole tower. -/
structure Selection where
  profile : Profile
  label : (ℂ → ℂ) → ℂ → ℂ
  restriction : Operator
  strip : Operator
  steps : ℕ
  margin : ℝ
  loss : ℝ
  scale : ℝ
  radius : ℝ
  threshold : ℝ
  valid : Settings profile label restriction strip steps margin loss scale radius threshold

theorem selection_exists : Nonempty Selection := by
  obtain ⟨C,_,h⟩ := settings
  obtain ⟨l,hl⟩ := h.exists
  obtain ⟨δ,_,p,L,R,Y,r,K,b⟩ := hl 3 (by norm_num)
  exact ⟨p,L,R,Y,l,3,C,δ,r,K,b⟩

/-- A chart equipped with the actual dynamical maps of the signed tower.
The final digit has not yet been applied. -/
structure Stage (o : Selection) (d : ℕ) extends Frame d (targetR o.radius) where
  family : ℂ → ℂ → ℂ
  domain : ℂ → Set ℂ
  coordinate : ℂ → ℂ
  external : ℂ → Set ℂ
  generated : Generated o.restriction o.strip o.radius o.threshold
    (history (units ang) d) family domain coordinate external
  formula : chart = gamma family o.radius coordinate

variable {o : Selection}

theorem Stage.control (f : Stage o d) :
    Control f.family f.domain o.radius f.coordinate f.external :=
  f.generated.control o.valid

def Stage.digit (f : Stage o d) : ℤ := digitOf (f.ang d)

def Stage.last (f : Stage o d) := window [] f.digit

def Stage.angle (f : Stage o d) (t : ℂ) := chi f.family o.radius (f.last t)

theorem Stage.window_eq (f : Stage o d) (t : ℂ) :
    f.last t = ((f.digit:ℂ)-t)⁻¹ := rfl

theorem Stage.physical_eq (f : Stage o d) (t : ℂ) :
    f.phase t = f.coordinate (f.angle t) := by
  rw [Frame.phase,f.formula]
  rfl

theorem Stage.absolute (f : Stage o d) :
    |(f.digit:ℝ)| = ((f.ang d).den:ℝ) := absolute_digit (f.signed d le_rfl)

theorem bad_stages (o : Selection) (hd : 0 < d) (hn : ¬ Supply d) :
    ∃ f : ℕ → Stage o d, Divergent (fun n => (f n).toFrame) ∧
      SameSigns (fun n => (f n).toFrame) ∧ ∀ n : ℕ, ¬ Crossing (f n).phase (n+1) := by
  have bad (n : ℕ) : ∃ f : Stage o d, High n f.ang d ∧ ¬ Crossing f.phase (n+1) := by
    by_contra! hh
    refine hn ⟨_,target_pos o.valid.radius.pos,n+1,by simp,max n o.threshold,?_⟩
    intro ang mH roots hc hs hq
    have hw : Blocks o.threshold ang (units ang) d := signed_blocks ang
      (fun i hi => hs i hi.le) (fun i hi => (le_max_right ..).trans_lt (hq i hi.le))
    obtain ⟨U,hu,hp⟩ := tower o.valid hc hw
    have he := hp d le_rfl
    rw [Presented,ite_eq_right hd.ne'] at he
    obtain ⟨F,Ω,α,D,h,hU⟩ := he
    have ht := hu.charts d le_rfl
    exact ⟨_,ht.node,ht.bounds,hh ⟨⟨ang,mH,roots,hc,hs,_,ht.node,ht.bounds⟩,F,Ω,α,D,h,hU⟩
      (fun i hi => (le_max_left ..).trans_lt (hq i hi))⟩
  choose f hf hg using bad
  obtain ⟨φ,hφ,hs⟩ := fixed_signs (fun n => (f n).toFrame)
  refine ⟨f ∘ φ,fun i hi => tendsto_atTop_mono ?_ hφ.tendsto_atTop,hs,?_⟩
  · intro n
    exact le_of_lt (by exact_mod_cast hf (φ n) i hi)
  intro n h
  exact hg _ (crossing_mono h (by gcongr; exact hφ.id_le _))

end LeanLibrary.EscapePaths
