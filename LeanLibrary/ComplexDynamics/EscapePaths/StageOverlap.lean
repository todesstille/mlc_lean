module

public import LeanLibrary.ComplexDynamics.EscapePaths.StagePanel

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


theorem Stage.Spacious.early (h : u₀.Spacious t) (hw : w ∈ CubicLog.strip) :
    u₀.Early t w ∧ w.re < u₀.reserve ∧ (o.steps:ℝ)+1 < u₀.reserve ∧
      w ∈ u₀.band t := by
  have he := h.2.2.2
  have hl := he
  unfold reserve at hl
  have hh := h.1.long h.2.1
  rw [(h.1.forward h.2.1).1] at hh
  have hp := abs_nonneg o.loss
  have hn := Nat.cast_nonneg (α := ℝ) o.steps
  obtain ⟨h₁,h₂⟩ := hw
  refine ⟨⟨h.1,h.2.1,?_⟩,by linarith,by linarith,⟨h₁,by linarith⟩⟩
  simp only [add_re,one_re]; constructor <;> linarith

theorem Stage.Spacious.finish (h : u₀.Spacious t) (hw : w ∈ CubicLog.strip)
    (hf : u₀.Fits t F) :
    F (magnify (u₀.angle t) (u₀.inverseFatou t w)) = u₀.attracting (t,w) := by
  obtain ⟨he,_,_,hb⟩ := h.early hw
  have hv := h.1.valid h.2.1
  unfold magnify
  rw [hf _ (hv.size hb)]
  have hh := hv.abel hb he.band
  simp only [parentMap,attracting,← hh,twist,← mul_div_assoc,mul_div_cancel₀ _ cv_nonzero]

structure Overlap (f : Stage o d) (F : ℂ → ℂ) (t v w z : ℂ) : Prop where
  start : f.Placed t w
  finish : f.Early t z
  left : |w.re| < f.reserve
  right : z.re < f.reserve
  length : ((o.steps+1:ℕ):ℝ) < f.reserve
  gap : w.re ≤ -o.loss-2
  low : -(10006*(o.steps:ℝ)+1) ≤ w.re
  band : z ∈ CubicLog.strip
  path : History F compactZone (f.repelling (t,w)) (f.attracting (t,z)) (o.steps+1)
  input : target (f.direction*w+f.offset t) = v
  output : target (f.direction*z) = normalizeValue (f.baseMap t) v

variable {f' : Stage e.selection d}

theorem Stage.Spacious.overlap (h : f'.Spacious t) (hf : f'.Fits t F)
    (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    ∃ w z, Overlap f' F t v w z := by
  obtain ⟨Z,z,hZ,hZ',hz,ht,hx,hy⟩ := (h.1.valid h.2.1).panel hv hd hp
  obtain ⟨w,hw,hb,hg,he⟩ := h.terminal hZ hZ'
  obtain ⟨hu,hr,hl,_⟩ := h.early hz
  obtain ⟨hh,hm⟩ := scaled_trip (g := F) (F := f'.family (f'.angle t)) (a := f'.angle t) (fun _ hx => hf _ hx) ht h.2.2.1
  refine ⟨w,z,hw,hu,hb,hr,by push_cast; exact hl,hg,?_,hz,?_,?_,?_⟩
  · rw [← he,endTime,add_re,add_re,one_re,(h.1.forward h.2.1).1] at hZ
    change -(10006*(e.time:ℝ)+1) ≤ w.re
    linarith
  · rw [repelling,he]
    exact hh.snoc hm (h.finish hz hf)
  · rw [← hw.project,he,hx]
  apply mul_left_cancel₀ (show turn t ≠ 0 from Complex.exp_ne_zero _)
  rw [← hu.project,← Int.cast_one (R := ℂ),
    Stage.period,hy]
  rfl

end LeanLibrary.EscapePaths
