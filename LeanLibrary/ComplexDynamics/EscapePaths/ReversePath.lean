module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseFamily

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


def glass (f : ℂ → ℂ) (z : ℂ) := conj (f (angleMirror z))

theorem glass_hol (hf : AnalyticAt ℂ F (angleMirror a)) :
    AnalyticAt ℂ (glass F) a := by
  have hh := hf.star_star
  change AnalyticAt ℂ (fun z => conj (F (conj z))) (conj (angleMirror a)) at hh
  simp only [angleMirror,map_neg,starRingEnd_self_apply] at hh
  unfold glass
  simpa only [comp_def,map_neg,angleMirror] using
    hh.comp (f := fun z : ℂ => -z) (x := a) analyticAt_id.neg

theorem NearPath.reflected (h : NearPath (angleMirror a) q C) :
    NearPath a (conj ∘ q) (fun n t => glass (C n t)) := by
  obtain ⟨ρ,hρ,hh⟩ := h.joint
  refine ⟨continuous_conj.comp h.cont,?_,⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [(phase_tend a).eventually h.hol] with p hp t using glass_hol (hp t)
  · filter_upwards [hh] with n hn
    have hm : MapsTo (fun p : J × ℂ => (p.1,angleMirror p.2)) (univ ×ˢ ball a ρ)
        (univ ×ˢ ball (angleMirror a) ρ) := by
      intro p hp
      refine ⟨mem_univ _,?_⟩
      simpa only [angleMirror,mem_ball,dist_neg_neg,dist_conj_conj] using hp.2
    exact continuous_conj.comp_continuousOn (hn.comp
      (continuous_fst.prodMk (angle_cont.comp continuous_snd)).continuousOn hm)
  intro ε hε
  filter_upwards [(phase_tend a).eventually (h.limit _ hε)] with p hp t
  rw [glass,comp_apply,← map_sub,norm_conj]
  exact hp t

def reverseClock (b : J → ℂ) (t : J) := angleMirror (b (unitInterval.symm t))

def reverseLog (C : ℕ → J → ℂ → ℂ) (n : ℕ) (t : J) (z : ℂ) :=
  angleMirror (C n (unitInterval.symm t) (angleMirror z))

theorem BoundaryLoop.reflected (p : BoundaryLoop D b) :
    BoundaryLoop (flip D) (reverseClock b) := by
  refine ⟨angle_cont.comp (p.cont.comp unitInterval.continuous_symm),?_,?_⟩
  · simp [reverseClock,p.shift,angleMirror]
  intro t ht
  change conj (target (angleMirror (b (unitInterval.symm t)))) ∈ D at ht
  rw [mirror_target,angle_involution] at ht
  exact p.outside _ ht

theorem LogMotion.reflected (h : LogMotion E b C) :
    LogMotion (reverseSet E) (reverseClock b) (reverseLog C) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact (h.near (angleMirror a)).reflected.opposite
  · simp [reverseClock,h.stop,angleMirror]
  · intro a
    filter_upwards [(phase_tend a).eventually (h.step (angleMirror a))] with p hp
    simp only [reflectPhase] at hp
    simp only [reverseLog,unitInterval.symm_one,unitInterval.symm_zero,hp]
    simp [angleMirror]
  intro a
  filter_upwards [(phase_tend a).eventually (h.out (angleMirror a))] with p hp t
  change conj (target (angleMirror (C p.1 (unitInterval.symm t) (angleMirror p.2)))) ∈ E p.1 (angleMirror p.2)
  rw [mirror_target,angle_involution]
  exact hp _

end LeanLibrary.EscapePaths
