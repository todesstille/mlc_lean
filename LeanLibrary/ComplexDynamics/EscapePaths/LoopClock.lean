module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseWing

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


/-- Run the lifted loop on the whole real axis, with unit increment. -/
def loopClock (b : J → ℂ) (x : ℝ) :=
  b (tick x) - timePoint (tick x) + x

theorem loopClock_floor (b : J → ℂ) (x : ℝ) :
    loopClock b x = b (tick x) + (⌊x⌋:ℤ) := by
  have he := congrArg (fun y : ℝ => (y:ℂ)) (Int.self_sub_fract x)
  simp only [loopClock,timePoint,tick_coe]
  push_cast at he
  linear_combination he

@[simp] theorem loopClock_zero (b : J → ℂ) : loopClock b 0 = b 0 := by
  have h : tick 0 = 0 := by apply Subtype.ext; simp [tick_coe]
  simp [loopClock_floor,h]

theorem loopClock_add (b : J → ℂ) (x : ℝ) (j : ℤ) :
    loopClock b (x+j) = loopClock b x+j := by
  have h : tick (x+j) = tick x := by apply Subtype.ext; simp [tick_coe]
  simp only [loopClock,h,ofReal_add,ofReal_intCast,add_assoc]

theorem loopClock_cont (hb : Continuous b) (he : b 1 = b 0 + 1) :
    Continuous (loopClock b) := by
  have hp := tick_cont (f := fun (_ : Unit) t => b t - timePoint t)
    ((hb.sub timePoint_cont).comp continuous_snd) (by intro a; simp [he,timePoint])
  exact (hp.comp ((continuous_const (y := ())).prodMk continuous_id)).add continuous_ofReal

def loopFamily (C : ℕ → J → ℂ → ℂ) (n : ℕ) (x : ℝ) (z : ℂ) :=
  loopClock (fun t => C n t z) x

theorem loopFamily_joint (ht : ContinuousOn (uncurry T) (univ ×ˢ K))
    (he : ∀ z ∈ K, T 1 z = T 0 z+1) :
    ContinuousOn (fun p : ℝ × ℂ => loopClock (fun t => T t p.2) p.1) (univ ×ˢ K) := by
  have hc : Continuous (uncurry (fun z : K => fun t => T t z-timePoint t)) :=
    (ht.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun z => ⟨mem_univ _,z.1.property⟩)).sub (timePoint_cont.comp continuous_snd)
  have hh := tick_cont hc (fun z => by simp [he _ z.property,timePoint])
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun z : ↥(univ ×ˢ K : Set (ℝ × ℂ)) => (⟨z.val.2,z.property.2⟩ : K)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hx := continuous_fst.comp (continuous_subtype_val (p := fun z : ℝ × ℂ => z ∈ univ ×ˢ K))
  exact (hh.comp (hz.prodMk hx)).add (continuous_ofReal.comp hx)

theorem LogMotion.clock_joint (h : LogMotion E b C) (hc : IsCompact K) :
    ∀ᶠ n in atTop, ContinuousOn (uncurry (loopFamily C n)) (univ ×ˢ K) := by
  have hm := motion_of_near (E := fun _ _ => univ) h.near
    (fun _ => Eventually.of_forall fun _ _ => mem_univ _)
  filter_upwards [hm.joint K hc,on_compact hc (fun z _ => h.step z)] with n hn he
  exact loopFamily_joint hn he

end LeanLibrary.EscapePaths
