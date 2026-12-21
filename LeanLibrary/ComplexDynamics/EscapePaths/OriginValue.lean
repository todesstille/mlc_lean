module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginTransit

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

def Origin.Fits (f : Origin o) (t : ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) 2, F z = f.parentMap (f.angle t,z)

theorem Origin.Placed.steps (h : u₁.Placed t w) (hf : u₁.Fits t F)
    (hi : u₁.Placed t (w+i)) :
    F^[i] (u₁.repelling (t,w)) = u₁.repelling (t,w+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : u₁.Placed t (w+i) := by
      refine ⟨h.1,h.2.1,?_⟩
      have ha := h.2.2.1
      have hb := hi.2.2.2
      simp only [endTime,add_re,one_re,natCast_re] at ha hb ⊢
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [iterate_succ_apply',ih hu,hu.abel hi]
    exact hf _ ((h.1.valid h.2.1).size hu.band)

theorem Origin.Early.steps (h : u₁.Early t z) (hf : u₁.Fits t F)
    (hi : u₁.Early t (z+i)) :
    F^[i] (u₁.attracting (t,z)) = u₁.attracting (t,z+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : u₁.Early t (z+i) := by
      refine ⟨h.1,h.2.1,?_⟩
      have ha := h.2.2.1
      have hb := hi.2.2.2
      simp only [add_re,one_re,natCast_re] at ha hb ⊢
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [iterate_succ_apply',ih hu,hu.abel hi]
    exact hf _ ((h.1.valid h.2.1).size hu.band)

def Origin.reserve (f : Origin o) := (f.width - o.loss)/5

theorem Origin.reserve_top (hf : Divergent (fun n => (f₄ n).child.toFrame)) :
    Tendsto (fun n => (f₄ n).reserve) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(Origin.growing hf).eventually (eventually_ge_atTop (5*b+o.loss))] with i hi
  unfold reserve; linarith

theorem Origin.Early.later (h : u₁.Early t z)
    (hz : z.re < u₁.reserve) (hi : (i:ℝ) < 3*u₁.reserve) :
    u₁.Early t (z+i) := by
  have hh := h.1.long h.2.1
  rw [(h.1.forward h.2.1).1] at hh
  have hu := h.2.2.1
  refine ⟨h.1,h.2.1,?_⟩
  simp only [add_re,one_re,natCast_re] at hu ⊢
  unfold reserve at hz hi
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

def Origin.reached (f : Origin o) (F : ℂ → ℂ) (t v p : ℂ) :=
  ∃ w z k, CylinderRead F (fun w => f.repelling (t,w)) (fun z => f.attracting (t,z))
    {w | f.Placed t w} {z | f.Early t z} f.direction (f.offset t) f.reserve v p w z k

open scoped Classical

def Origin.value (f : Origin o) (F : ℂ → ℂ) (t v : ℂ) :=
  if h : ∃ p, f.reached F t v p then h.choose else 0

theorem Origin.reached.value (h : u₁.reached F t v p) :
    u₁.value F t v = p := by
  have he : ∃ y, u₁.reached F t v y := ⟨p,h⟩
  rw [Origin.value,dite_eq_left he]
  obtain ⟨_,_,_,ha⟩ := he.choose_spec
  obtain ⟨_,_,_,hb⟩ := h
  exact ha.unique hb u₁.sign_direction (fun _ hx _ hy he => Origin.Early.injective hx hy he)

theorem Origin.early_value (hf : u₁.Fits t F) (hw : u₁.Placed t w) (hz : u₁.Early t z)
    (hb : |w.re| < u₁.reserve) (hm : z.re < u₁.reserve) (hk : (k:ℝ) < u₁.reserve)
    (hi : target (u₁.direction*w+u₁.offset t) = v)
    (he : F^[k] (u₁.repelling (t,w)) = u₁.attracting (t,z)) :
    u₁.value F t v = target (u₁.direction*z) :=
  Origin.reached.value ⟨w,z,k,hw,hb,hk,hi,he,rfl,fun _ hh => hw.steps hf hh,
    fun _ hh => ⟨hz.later hm hh,hz.steps hf (hz.later hm hh)⟩⟩

/-- Single valued map for all finite readings. Its definition at
unreached points is temporary, prior to filling in the central disk. -/
def Origin.fullMap (f : Origin o) (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  turn p.1 * f.value (fun z => G (f.angle p.1,z)) p.1 p.2

end LeanLibrary.EscapePaths
