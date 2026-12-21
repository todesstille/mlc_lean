module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstTransition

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


def reverseFamily (G : ℕ → ℂ × ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  conj (G n (angleMirror p.1,conj p.2))

def reverseSet (E : ℕ → ℂ → Set ℂ) (n : ℕ) (t : ℂ) :=
  flip (E n (angleMirror t))

def reflectPhase (p : ℕ × ℂ) := (p.1,angleMirror p.2)

def reflectPair (p : ℕ × ℂ × ℂ) := (p.1,angleMirror p.2.1,conj p.2.2)

theorem angle_involution (a : ℂ) : angleMirror (angleMirror a) = a := by simp [angleMirror]

theorem angle_cont : Continuous angleMirror := continuous_conj.neg

theorem phase_tend (a : ℂ) : Tendsto reflectPhase (nearby a) (nearby (angleMirror a)) :=
  tendsto_fst.prodMk (angle_cont.continuousAt.tendsto.comp tendsto_snd)

theorem pair_tend (a z : ℂ) : Tendsto reflectPair ((atTop : Filter ℕ) ×ˢ 𝓝 (a,z))
    (atTop ×ˢ 𝓝 (angleMirror a,conj z)) :=
  tendsto_fst.prodMk (((angle_cont.comp continuous_fst).prodMk
    (continuous_conj.comp continuous_snd)).continuousAt.tendsto.comp tendsto_snd)

theorem Family.reflected (h : Family F D G) :
    Family (mirror F) (flip D) (reverseFamily G) := by
  constructor
  · intro a z hz
    filter_upwards [(pair_tend a z).eventually (h.analytic _ _ hz)] with p hp
    have hh := hp.star_star
    change AnalyticAt ℂ (fun q : ℂ × ℂ => conj (G p.1 (conj q.1,conj q.2)))
      (conj (angleMirror p.2.1),conj (conj p.2.2)) at hh
    simp only [angleMirror,map_neg,starRingEnd_self_apply] at hh
    have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => (-q.1,q.2)) p.2 :=
      analyticAt_fst.neg.prod analyticAt_snd
    unfold reverseFamily
    simpa only [comp_def,map_neg,angleMirror] using
      hh.comp (f := fun q : ℂ × ℂ => (-q.1,q.2)) hu
  intro a z hz
  have hh := (h.limit (angleMirror a) (conj z) hz).comp (pair_tend a z)
  have he := continuous_conj.continuousAt.tendsto.comp hh
  rw [map_mul,mirror_rotation,angle_involution] at he
  exact he

theorem Reads.reflected (h : Reads F D G E) :
    Reads (mirror F) (flip D) (reverseFamily G) (reverseSet E) := by
  intro a z hz hn hm
  have h₀ : conj z ≠ 0 := by simpa using hn
  have h₁ : F (conj z) ≠ 0 := by simpa [mirror] using hm
  filter_upwards [(pair_tend a z).eventually (h _ _ hz h₀ h₁)] with p hp
  simpa only [reflectPair,reverseSet,mem_preimage,flip,reverseFamily,
    starRingEnd_self_apply] using hp

theorem mirror_target (a : ℂ) : conj (target a) = target (angleMirror a) := by
  rw [target,target,mirror_rotation]
  simp [angleMirror]

end LeanLibrary.EscapePaths
