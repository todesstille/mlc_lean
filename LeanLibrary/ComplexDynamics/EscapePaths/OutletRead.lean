module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageOutlet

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}

open LeanLibrary.OutgoingRigidity LeanLibrary.SignedFatouSheet


theorem Stage.Placed.project (h : u₀.Placed t w) :
    u₀.projection t (u₀.endTime t w) = target (u₀.direction*w+u₀.offset t) := by
  rw [orientation]
  change turn t * target (u₀.clock t (u₀.endTime t w)) = _
  rw [(h.1.forward h.2.1).2,endTime,flight,mul_add,mul_add,← mul_assoc,Stage.sq,one_mul,mul_one]
  have hi : ∃ j : ℤ, (j:ℂ) = u₀.direction - u₀.digit := by
    exact ⟨-((u₀.ang d).num) - u₀.digit,by simp [direction]⟩
  obtain ⟨j,hj⟩ := hi
  rw [show u₀.direction*w+u₀.direction+(u₀.angle t)⁻¹ =
    (u₀.direction*w+u₀.offset t)+t+j by rw [hj,offset]; ring,target_shift]
  rw [EscapePaths.target,EscapePaths.target,turn,turn,turn,← Complex.exp_add]
  congr 1
  ring

theorem Stage.Placed.read (h : u₀.Placed t w) :
    u₀.repelling (t,w) ∈ u₀.parentExternal (u₀.angle t) ↔
      target (u₀.direction*w+u₀.offset t) ∈ u₀.escapingSet t := by
  rw [← h.project,(h.1.valid h.2.1).read h.band,parentExternal,mem_preimage,scaled,repelling]
  simp only [mul_div_cancel₀ _ cv_nonzero,mul_div_cancel_left₀ _
    (show turn (u₀.angle t) ≠ 0 from Complex.exp_ne_zero _)]

theorem Stage.placed (hf : Divergent (fun n => (f₀ n).toFrame))
    (a : ℂ) (hw : w ∈ outlet (-o.loss)) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w), (f₀ p.1).Placed p.2.1 p.2.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2.re) (atTop ×ˢ 𝓝 (a,w)) (𝓝 w.re) :=
    continuous_re.continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
  filter_upwards [ht.eventually (Stage.eventually_room hf a),
    he.eventually (gt_mem_nhds (show w.re < -o.loss from hw)),
    he.eventually (lt_mem_nhds (sub_one_lt _)),
    tendsto_fst.eventually ((Stage.growing hf).eventually (eventually_gt_atTop (1-w.re)))]
    with p hu h₁ h₂ h₃
  obtain ⟨hr,hm⟩ := hu
  refine ⟨hr,hm,?_⟩
  have hb : (f₀ p.1).width ≤ ((f₀ p.1).flight p.2.1).re := hr.long hm
  have hc : ((f₀ p.1).flight p.2.1).re = |((f₀ p.1).angle p.2.1)⁻¹.re| := (hr.forward hm).1
  simp only [endTime,add_re,one_re]
  constructor <;> linarith

end LeanLibrary.EscapePaths
