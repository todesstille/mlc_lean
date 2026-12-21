module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginBand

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

def Origin.endTime (f : Origin o) (t w : ℂ) := w + 1 + f.flight t

def Origin.repelling (f : Origin o) (p : ℂ × ℂ) :=
  turn (f.angle p.1) * f.inverseFatou p.1 (f.endTime p.1 p.2) / criticalValue

def Origin.parentMap (f : Origin o) (p : ℂ × ℂ) :=
  turn p.1 * (f.family p.1 (criticalValue * p.2) / criticalValue)

def Origin.parentExternal (f : Origin o) (a : ℂ) := scaled a ⁻¹' f.external a

def Origin.Placed (f : Origin o) (t w : ℂ) :=
  f.Room ∧ t ∈ ball (0:ℂ) f.width ∧ 1 < (f.endTime t w).re ∧
    (f.endTime t w).re < |(f.angle t)⁻¹.re|-o.loss+1

theorem Origin.Placed.band (h : u₁.Placed t w) : u₁.endTime t w ∈ u₁.band t :=
  ⟨h.2.2.1.le,h.2.2.2.le⟩

theorem Origin.Placed.analytic (h : u₁.Placed t w) :
    AnalyticAt ℂ u₁.repelling (t,w) := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign 1 from Or.inl rfl)
  have he := HolomorphicCollar.sheet_analytic hs (p := t) (x := u₁.endTime t w)
    ⟨h.2.1,h.2.2⟩
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => u₁.angle p.1) (t,w) :=
    (h.1.angle t h.2.1).comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (x := (t,w)) analyticAt_fst
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => u₁.flight p.1) (t,w) :=
    (h.1.flight t h.2.1).comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (x := (t,w)) analyticAt_fst
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,u₁.endTime p.1 p.2)) (t,w) :=
    analyticAt_fst.prod ((analyticAt_snd.fun_add analyticAt_const).fun_add hf)
  exact (((turn_jet.1 _ (mem_univ _)).comp ha).fun_mul (he.comp
    (f := fun p : ℂ × ℂ => (p.1,u₁.endTime p.1 p.2)) ht)).div_const

theorem Origin.Placed.abel (h : u₁.Placed t w) (h' : u₁.Placed t (w+1)) :
    u₁.repelling (t,w+1) = u₁.parentMap (u₁.angle t,u₁.repelling (t,w)) := by
  have he : u₁.endTime t (w+1) = u₁.endTime t w + 1 := by unfold endTime; ring
  have hv := h'.band
  rw [he] at hv
  have hh := (h.1.valid h.2.1).abel h.band hv
  simp only [repelling,parentMap,he,← hh,twist,← mul_div_assoc,mul_div_cancel₀ _ cv_nonzero]

def Origin.attracting (f : Origin o) (p : ℂ × ℂ) :=
  turn (f.angle p.1) * f.inverseFatou p.1 (p.2+1) / criticalValue

def Origin.Early (f : Origin o) (t w : ℂ) :=
  f.Room ∧ t ∈ ball (0:ℂ) f.width ∧ 1 < (w+1).re ∧
    (w+1).re < |(f.angle t)⁻¹.re|-o.loss+1

theorem Origin.Early.band (h : u₁.Early t w) : w+1 ∈ u₁.band t :=
  ⟨h.2.2.1.le,h.2.2.2.le⟩

theorem Origin.Early.analytic (h : u₁.Early t w) :
    AnalyticAt ℂ u₁.attracting (t,w) := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign 1 from Or.inl rfl)
  have he := HolomorphicCollar.sheet_analytic hs (p := t) (x := w+1) ⟨h.2.1,h.2.2⟩
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => u₁.angle p.1) (t,w) :=
    (h.1.angle t h.2.1).comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (x := (t,w)) analyticAt_fst
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,p.2+1)) (t,w) :=
    analyticAt_fst.prod (analyticAt_snd.fun_add analyticAt_const)
  exact (((turn_jet.1 _ (mem_univ _)).comp ha).fun_mul (he.comp
    (f := fun p : ℂ × ℂ => (p.1,p.2+1)) ht)).div_const

theorem Origin.Early.abel (h : u₁.Early t w) (h' : u₁.Early t (w+1)) :
    u₁.attracting (t,w+1) = u₁.parentMap (u₁.angle t,u₁.attracting (t,w)) := by
  have hh := (h.1.valid h.2.1).abel h.band h'.band
  simp only [attracting,parentMap,← hh,twist,← mul_div_assoc,mul_div_cancel₀ _ cv_nonzero]

theorem Origin.Early.project (h : u₁.Early t w) :
    u₁.projection t (w+1) = turn t * target (u₁.direction*w) := by
  rw [← Int.cast_one (R := ℂ),period,orientation]
  change turn t * target (u₁.clock t w) = _
  rw [(h.1.forward h.2.1).2]

theorem Origin.Early.read (h : u₁.Early t w) :
    u₁.attracting (t,w) ∈ u₁.parentExternal (u₁.angle t) ↔
      turn t * target (u₁.direction*w) ∈ u₁.escapingSet t := by
  rw [← h.project,(h.1.valid h.2.1).read h.band,parentExternal,mem_preimage,scaled,attracting]
  simp only [mul_div_cancel₀ _ cv_nonzero,mul_div_cancel_left₀ _
    (show turn (u₁.angle t) ≠ 0 from Complex.exp_ne_zero _)]

theorem Origin.early_band (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (a : ℂ) (hw : 0 < w.re) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w), (f₄ p.1).Early p.2.1 p.2.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2.re) (atTop ×ˢ 𝓝 (a,w)) (𝓝 w.re) :=
    continuous_re.continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
  filter_upwards [ht.eventually (Origin.eventually_room hf a),
    he.eventually (lt_mem_nhds hw),he.eventually (gt_mem_nhds (lt_add_one _)),
    ht.eventually ((Origin.long_flight hf a).eventually (eventually_gt_atTop (w.re+1+o.loss)))]
    with p hu h₁ h₂ h₃
  obtain ⟨hr,hm⟩ := hu
  refine ⟨hr,hm,?_⟩
  have hc : ((f₄ p.1).flight p.2.1).re = |((f₄ p.1).angle p.2.1)⁻¹.re| := (hr.forward hm).1
  simp only [add_re,one_re]
  constructor <;> linarith

end LeanLibrary.EscapePaths
