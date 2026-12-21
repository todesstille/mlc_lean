module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginReading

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

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


variable {f' : Origin e.selection}

theorem Origin.Valid.panel (h : f'.Valid t) (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    ∃ Z w, |(f'.angle t)⁻¹.re|-10006*e.time ≤ Z.re ∧
      Z.re+2 ≤ |(f'.angle t)⁻¹.re|-e.loss+1 ∧ w ∈ CubicLog.strip ∧
      Trip (f'.family (f'.angle t)) (f'.angle t) e.time (f'.inverseFatou t Z) (f'.inverseFatou t w) ∧
      f'.projection t Z = v ∧ f'.projection t w = f'.localMap t v := by
  obtain ⟨Z,w,hz,hz',hw,ht,hx,hy⟩ := e.signed_cross h.parent_based
    (ball_subset_ball e.selection.valid.fits h.small) h.sector
    (show SheetVertex.Sign 1 from Or.inl rfl) hv hd hp
  rw [Origin.family,h.turn_eq] at hx
  exact ⟨Z,w,hz,hz',hw,ht,hx,congrArg (turn t * ·) hy⟩

def Origin.Spacious (f : Origin o) (t : ℂ) :=
  f.Room ∧ t ∈ ball (0:ℂ) f.width ∧ ‖turn (f.angle t)‖ ≤ 2 ∧
    3+|o.loss|+10006*o.steps < f.reserve

theorem Origin.spacious (hf : Divergent (fun n => (f₄ n).child.toFrame)) (a : ℂ) :
    ∀ᶠ p in nearby a, (f₄ p.1).Spacious p.2 := by
  have ht := ((turn_deriv 0).continuousAt.tendsto.comp (Origin.angle_zero hf a)).norm
  rw [turn_jet.2.1,norm_one] at ht
  filter_upwards [Origin.eventually_room hf a,ht.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    tendsto_fst.eventually ((Origin.reserve_top hf).eventually
      (eventually_gt_atTop (3+|o.loss|+10006*o.steps)))] with p hp hh hu
  exact ⟨hp.1,hp.2,hh,hu⟩

theorem Origin.Spacious.terminal (h : u₁.Spacious t)
    (h₁ : |(u₁.angle t)⁻¹.re|-10006*o.steps ≤ z.re)
    (h₂ : z.re+2 ≤ |(u₁.angle t)⁻¹.re|-o.loss+1) :
    ∃ w, u₁.Placed t w ∧ |w.re| < u₁.reserve ∧ w.re ≤ -o.loss-2 ∧
      u₁.endTime t w = z := by
  have ht := (h.1.forward h.2.1).1
  have hb := h.1.long h.2.1
  have he := h.2.2.2
  have hl := he
  unfold reserve at hl
  let w := z-1-u₁.flight t
  have hw : u₁.endTime t w = z := by unfold endTime w; ring
  have hz : w.re = z.re-1-|(u₁.angle t)⁻¹.re| := by simp [w,ht]
  have ha := le_abs_self o.loss
  have hc := neg_le_abs o.loss
  have hn := Nat.cast_nonneg (α := ℝ) o.steps
  refine ⟨w,⟨h.1,h.2.1,by rw [hw]; constructor <;> linarith⟩,abs_lt.mpr ?_,by linarith,hw⟩
  constructor <;> linarith

theorem Origin.Spacious.early (h : u₁.Spacious t) (hw : w ∈ CubicLog.strip) :
    u₁.Early t w ∧ w.re < u₁.reserve ∧ (o.steps:ℝ)+1 < u₁.reserve ∧
      w ∈ u₁.band t := by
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

theorem Origin.Spacious.finish (h : u₁.Spacious t) (hw : w ∈ CubicLog.strip)
    (hf : u₁.Fits t F) :
    F (magnify (u₁.angle t) (u₁.inverseFatou t w)) = u₁.attracting (t,w) := by
  obtain ⟨he,_,_,hb⟩ := h.early hw
  have hv := h.1.valid h.2.1
  unfold magnify
  rw [hf _ (hv.size hb)]
  have hh := hv.abel hb he.band
  simp only [parentMap,attracting,← hh,twist,← mul_div_assoc,mul_div_cancel₀ _ cv_nonzero]

structure OriginOverlap (f : Origin o) (F : ℂ → ℂ) (t v w z : ℂ) : Prop where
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

theorem Origin.Spacious.overlap (h : f'.Spacious t) (hf : f'.Fits t F)
    (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    ∃ w z, OriginOverlap f' F t v w z := by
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
    Origin.period,hy]
  rfl

end LeanLibrary.EscapePaths
