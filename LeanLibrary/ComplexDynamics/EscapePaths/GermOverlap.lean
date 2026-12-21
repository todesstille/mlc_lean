module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageOverlap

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


theorem Overlap.matches (h : Overlap u₀ F t v w z) (hf : u₀.Fits t F) :
    u₀.value F t v = normalizeValue (u₀.baseMap t) v :=
  (Stage.early_value hf h.start h.finish h.left h.right h.length h.input
    h.path.value).trans h.output

theorem Stage.value_zero (f : Stage o d) (F : ℂ → ℂ) (t : ℂ) :
    f.value F t 0 = 0 := by
  apply dite_eq_right
  rintro ⟨_,_,_,_,h⟩
  exact Complex.exp_ne_zero _ h.input

theorem norm_value_zero (h : Based g S) : normalizeValue g 0 = 0 := by
  rw [normalizeValue,mul_zero,(base_data h.base).zero,zero_div]

variable {f' : Stage e.selection d}

theorem Stage.Spacious.matches (h : f'.Spacious t) (hf : f'.Fits t F)
    (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    f'.value F t v = normalizeValue (f'.baseMap t) v := by
  rcases eq_or_ne v 0 with rfl|hv
  · rw [value_zero,norm_value_zero (h.1.valid h.2.1).based]
  obtain ⟨_,_,hh⟩ := h.overlap hf hv hd hp
  exact hh.matches hf

theorem StageLimit.local_value (h : StageLimit f₀ g S) (a : ℂ)
    (hv : v ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun p : ℕ × ℂ × ℂ => normalizeValue ((f₀ p.1).baseMap p.2.1) p.2.2)
      (atTop ×ˢ 𝓝 (a,v)) (𝓝 (normalizeValue g v)) := by
  have ht := (turn_deriv a).continuousAt.tendsto.comp (phase_flow a v).lim
  have hn : turn a ≠ 0 := Complex.exp_ne_zero _
  have hh := (h.family.limit a v hv).div ht hn
  rw [mul_div_cancel_left₀ _ hn] at hh
  exact hh.congr' (Eventually.of_forall fun p =>
    mul_div_cancel_left₀ _ (show turn p.2.1 ≠ 0 from Complex.exp_ne_zero _))

def Fitting (f : ℕ → Stage o d) (G : ℕ → ℂ × ℂ → ℂ) : Prop :=
  ∀ a : ℂ, ∀ᶠ p in nearby a, (f p.1).Fits p.2 (frozen G p.1 ((f p.1).angle p.2))

theorem StageLimit.central (h : StageLimit f₂ g S) (hf : Fitting f₂ G) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,(0:ℂ)), extended f₂ G p.1 p.2 =
      (f₂ p.1).localAction p.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,(0:ℂ))) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := (h.local_value a (mem_ball_self (by norm_num : (0:ℝ) < 27/8))).norm
  rw [norm_value_zero h.based,norm_zero] at he
  have hz : Tendsto (fun p : ℕ × ℂ × ℂ => ‖criticalValue*p.2.2‖)
      (atTop ×ˢ 𝓝 (a,(0:ℂ))) (𝓝 0) := by
    simpa using ((continuousAt_snd.tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (a,(0:ℂ))))).const_mul criticalValue).norm
  filter_upwards [ht.eventually (Stage.spacious h.large a),ht.eventually (hf a),
    he.eventually (gt_mem_nhds e.edge_pos),hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with p hp hh hu hv
  exact congrArg (turn p.2.1 * ·) (hp.matches hh hv hu)

end LeanLibrary.EscapePaths
