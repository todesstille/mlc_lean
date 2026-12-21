module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginPanel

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

theorem OriginOverlap.matches (h : OriginOverlap u₁ F t v w z) (hf : u₁.Fits t F) :
    u₁.value F t v = normalizeValue (u₁.baseMap t) v :=
  (Origin.early_value hf h.start h.finish h.left h.right h.length h.input
    h.path.value).trans h.output

theorem Origin.value_zero (f : Origin o) (F : ℂ → ℂ) (t : ℂ) :
    f.value F t 0 = 0 := by
  apply dite_eq_right
  rintro ⟨_,_,_,_,h⟩
  exact Complex.exp_ne_zero _ h.input

variable {f' : Origin e.selection}

theorem Origin.Spacious.matches (h : f'.Spacious t) (hf : f'.Fits t F)
    (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    f'.value F t v = normalizeValue (f'.baseMap t) v := by
  rcases eq_or_ne v 0 with rfl|hv
  · rw [value_zero,norm_value_zero (h.1.valid h.2.1).based]
  obtain ⟨_,_,hh⟩ := h.overlap hf hv hd hp
  exact hh.matches hf

theorem OriginLimit.local_value (h : OriginLimit f₄ g S) (a : ℂ)
    (hv : v ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun p : ℕ × ℂ × ℂ => normalizeValue ((f₄ p.1).baseMap p.2.1) p.2.2)
      (atTop ×ˢ 𝓝 (a,v)) (𝓝 (normalizeValue g v)) := by
  have ht := (turn_deriv a).continuousAt.tendsto.comp (phase_flow a v).lim
  have hn : turn a ≠ 0 := Complex.exp_ne_zero _
  have hh := (h.family.limit a v hv).div ht hn
  rw [mul_div_cancel_left₀ _ hn] at hh
  exact hh.congr' (Eventually.of_forall fun p =>
    mul_div_cancel_left₀ _ (show turn p.2.1 ≠ 0 from Complex.exp_ne_zero _))

def OriginFitting (f : ℕ → Origin o) (G : ℕ → ℂ × ℂ → ℂ) : Prop :=
  ∀ a : ℂ, ∀ᶠ p in nearby a, (f p.1).Fits p.2 (frozen G p.1 ((f p.1).angle p.2))

theorem OriginLimit.central (h : OriginLimit f₅ g S) (hf : OriginFitting f₅ G) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,(0:ℂ)), originExtended f₅ G p.1 p.2 =
      (f₅ p.1).localAction p.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,(0:ℂ))) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := (h.local_value a (mem_ball_self (by norm_num : (0:ℝ) < 27/8))).norm
  rw [norm_value_zero h.based,norm_zero] at he
  have hz : Tendsto (fun p : ℕ × ℂ × ℂ => ‖criticalValue*p.2.2‖)
      (atTop ×ˢ 𝓝 (a,(0:ℂ))) (𝓝 0) := by
    simpa using ((continuousAt_snd.tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (a,(0:ℂ))))).const_mul criticalValue).norm
  filter_upwards [ht.eventually (Origin.spacious h.large a),ht.eventually (hf a),
    he.eventually (gt_mem_nhds e.edge_pos),hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with p hp hh hu hv
  exact congrArg (turn p.2.1 * ·) (hp.matches hh hv hu)

theorem OriginLimit.core_limit (h : OriginLimit f₄ g S) (hv : v ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun n => normalizeValue ((f₄ n).baseMap 0) v) atTop (𝓝 (normalizeValue g v)) :=
  slice_limit (P := fun n a => normalizeValue ((f₄ n).baseMap a)) (h.local_value 0 hv)

theorem OriginLimit.overlaps (h : OriginLimit f₅ g S) (hf : OriginFitting f₅ G)
    (hv : v ∈ ball (0:ℂ) (27/8)) (hn : v ≠ 0) (hh : ‖normalizeValue g v‖ < e.edge) :
    ∃ x y : ℕ → ℂ, ∀ᶠ n in atTop,
      OriginOverlap (f₅ n) (frozen G n ((f₅ n).angle 0)) 0 v (x n) (y n) := by
  let T (n : ℕ) (x y : ℂ) := OriginOverlap (f₅ n) (frozen G n ((f₅ n).angle 0)) 0 v x y
  have ht : Tendsto (fun n : ℕ => (n,(0:ℂ))) atTop (nearby 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have he : ∀ᶠ n in atTop, ∃ x y, T n x y := by
    filter_upwards [ht.eventually (Origin.spacious h.large 0),ht.eventually (hf 0),
      (h.core_limit hv).norm.eventually (gt_mem_nhds hh)] with n hp hx hu
    exact hp.overlap hx hn (mem_ball_zero_iff.mp (scale_small (mem_ball_zero_iff.mp hv))) hu
  choose! x y hxy using (show ∀ n : ℕ, (∃ x y, T n x y) → ∃ x y, T n x y from fun _ hh => hh)
  exact ⟨x,y,he.mono hxy⟩

end LeanLibrary.EscapePaths
