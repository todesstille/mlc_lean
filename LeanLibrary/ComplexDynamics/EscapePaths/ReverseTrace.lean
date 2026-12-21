module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseTerminal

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


theorem flow_analytic_flip (h : AnalyticAt ℂ (G n) (angleMirror a,conj z)) :
    AnalyticAt ℂ (reverseFamily G n) (a,z) := by
  have hh := h.star_star
  change AnalyticAt ℂ (fun q : ℂ × ℂ => conj (G n (conj q.1,conj q.2)))
    (conj (angleMirror a),conj (conj z)) at hh
  simp only [angleMirror,map_neg,starRingEnd_self_apply] at hh
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => (-q.1,q.2)) (a,z) :=
    analyticAt_fst.neg.prod analyticAt_snd
  unfold reverseFamily
  simpa only [comp_def,map_neg,angleMirror] using
    hh.comp (f := fun q : ℂ × ℂ => (-q.1,q.2)) hu

theorem Flow.reflected (h : Flow (angleMirror a,conj z) G v) :
    Flow (a,z) (reverseFamily G) (conj v) := by
  refine ⟨?_,continuous_conj.continuousAt.tendsto.comp (h.lim.comp (pair_tend _ _))⟩
  filter_upwards [(pair_tend a z).eventually h.hol] with p hp using
    flow_analytic_flip (G := G) hp

theorem InverseAt.reflected (h : InverseAt G Yₙ (-1) (angleMirror a) (conj z) v) :
    InverseAt (reverseFamily G) (reverseFamily Yₙ) 1 a z (conj v) := by
  refine ⟨h.1.reflected,?_⟩
  filter_upwards [(pair_tend a z).eventually h.2] with p hp
  have hu := congrArg (conj : ℂ → ℂ) hp
  simp only [reflectPair,map_mul,mirror_rotation,angle_involution,mirror_target] at hu
  simp only [reverseFamily,starRingEnd_self_apply,hu,neg_one_mul,one_mul]
  simp [angleMirror]

theorem TraceBand.reflected (h : TraceBand Yₙ (flightSpan B δ) v (returnTest (-1) E) E) :
    TraceBand (reverseFamily Yₙ) (flightSpan (fun n => glass (B n)) δ)
      (conj v) (returnTest 1 (reverseSet E)) (reverseSet E) := by
  intro ε he
  obtain ⟨L,hl,hh⟩ := h ε he
  refine ⟨L,hl,fun a => ?_⟩
  filter_upwards [(phase_tend a).eventually (hh _)] with p hp z hz
  have hu : conj z ∈ insideBand (flightSpan B δ p.1 (angleMirror p.2)) L := by
    simpa [insideBand,flightSpan,glass] using hz
  obtain ⟨ha,hb,hc⟩ := hp (conj z) hu
  refine ⟨flow_analytic_flip ha,?_,?_⟩
  · rw [reverseFamily,← map_sub,norm_conj]
    exact hb
  intro ht
  simp only [reverseSet,flip,mem_preimage,reverseFamily,starRingEnd_self_apply]
  apply hc
  simp only [returnTest,reverseSet,flip,mem_preimage,map_mul,mirror_rotation,mirror_target,
    one_mul,reflectPhase,neg_one_mul,angleMirror] at ht ⊢
  exact ht

theorem TargetMotion.reflected (h : TargetMotion E q W) :
    TargetMotion (reverseSet E) (conj ∘ q) (fun n t => glass (W n t)) := by
  refine motion_of_near (fun a => (h.near _).reflected) ?_
  intro a
  filter_upwards [(phase_tend a).eventually (h.external _)] with p hp t
  change conj (conj (W p.1 t (angleMirror p.2))) ∈ E p.1 (angleMirror p.2)
  rw [conj_conj]
  exact hp t

theorem atFlight_flip (Yₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) :
    atFlight (reverseFamily Yₙ) (fun n => glass (B n)) = reverseFamily (atFlight Yₙ B) := by
  funext n p
  simp only [atFlight,reverseFamily,glass,map_add,starRingEnd_self_apply]

theorem loopClock_conj (b : J → ℂ) (x : ℝ) :
    conj (loopClock b x) = loopClock (conj ∘ b) x := by simp [loopClock_floor]

def DirectJoin (D : Set ℂ) (E : ℕ → ℂ → Set ℂ) (p : ℂ)
    (Yₙ : ℕ → ℂ × ℂ → ℂ) (w : ℂ) :=
  ∃ q W, TargetMotion E q W ∧ (∀ t, q t ∉ D) ∧ q 1 = p ∧
    (∀ n z, W n 0 z = Yₙ n (z,w)) ∧ ∀ n z, W n 1 z = p

theorem DirectJoin.reflected (h : DirectJoin D E p Yₙ w) :
    DirectJoin (flip D) (reverseSet E) (conj p) (reverseFamily Yₙ) (conj w) := by
  obtain ⟨q,W,hm,hq,h₁,h₀,he⟩ := h
  exact ⟨_,_,hm.reflected,fun t => by simpa [flip] using hq t,
    by simp [h₁],fun n z => by simp [glass,reverseFamily,h₀],fun n z => by simp [glass,he]⟩

theorem DirectJoin.terminal (h : DirectJoin D E (target (b 0)) (atFlight Yₙ B) (b 0-i)) :
    ∃ q W, TerminalJoin D E b (still b) Yₙ B (fun _ _ => 0) i q W := by
  obtain ⟨q,W,hm,hq,h₁,h₀,he⟩ := h
  exact ⟨_,_,fun _ => Eventually.of_forall fun p => by simp [still,h₀],
    hm,fun _ _ => Eventually.of_forall fun n _ _ => he n _,h₁,hq⟩

end LeanLibrary.EscapePaths
