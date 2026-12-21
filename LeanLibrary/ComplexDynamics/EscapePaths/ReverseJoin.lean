module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReversePath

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


theorem connected_flip (h : IsPreconnected D) : IsPreconnected (flip D) := by
  have he : flip D = conj '' D := by
    ext1 z
    constructor
    · exact fun hz => ⟨conj z,hz,starRingEnd_self_apply _⟩
    rintro ⟨u,hu,rfl⟩
    simpa [flip] using hu
  rw [he]
  exact h.image _ continuous_conj.continuousOn

theorem flip_transient (F : ℂ → ℂ) (D : Set ℂ) :
    flip (transient F D) = transient (mirror F) (flip D) := by
  have hh (n : ℕ) (z : ℂ) : conj ((mirror F)^[n] z) = F^[n] (conj z) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',mirror,starRingEnd_self_apply,ih]
  ext1 z
  simp only [flip,mem_preimage,transient,mem_ofPred,hh]

theorem phase_tend_zero : Tendsto reflectPhase (nearby 0) (nearby 0) := by
  simpa [angleMirror] using phase_tend 0

theorem JoinedNear.from_flip {x y : ℕ → ℂ → ℂ}
    (h : JoinedNear 0 (reverseSet E) (flip S) (conj u) (conj v)
      (fun n => glass (x n)) (fun n => glass (y n))) :
    JoinedNear 0 E S u v x y := by
  obtain ⟨q,C,hq,hs,h₀,h₁,he⟩ := h
  have hq' := NearPath.reflected (a := 0) (q := q) (C := C) (by simpa [angleMirror] using hq)
  refine ⟨_,_,hq',fun t => hs t,by simp [h₀],by simp [h₁],?_⟩
  filter_upwards [phase_tend_zero.eventually he] with p hp
  simp only [reflectPhase,glass,reverseSet,mem_preimage,flip,angle_involution] at hp
  exact ⟨by simp [glass,hp.1],by simp [glass,hp.2.1],hp.2.2⟩

theorem JoinedNear.end_eq {x y z : ℕ → ℂ → ℂ}
    (h : JoinedNear a E S u v x y)
    (he : ∀ᶠ p in nearby a, y p.1 p.2 = z p.1 p.2) : JoinedNear a E S u v x z := by
  obtain ⟨q,C,hq,hs,h₀,h₁,ha⟩ := h
  refine ⟨q,C,hq,hs,h₀,h₁,?_⟩
  filter_upwards [ha,he] with p hp hv using ⟨hp.1,hp.2.1.trans hv,hp.2.2⟩

theorem FirstAttachments.from_flip
    (h : FirstAttachments (mirror F) (flip D) (flip S) (reverseFamily G) (reverseSet E)
      (conj v) (fun n t => glass (W n (unitInterval.symm t))) 0)
    (hm : Meets W W 0 1) :
    FirstAttachments F D S G E v W 0 := by
  intro u hu he x hx hy
  have ha : conj u ∈ flip D := by simpa [flip] using hu
  have hb : mirror F (conj u) = conj v := by simp [mirror,he]
  have hc : Tendsto (uncurry (fun n => glass (x n))) (nearby 0) (𝓝 (conj u)) :=
    continuous_conj.continuousAt.tendsto.comp (hx.comp phase_tend_zero)
  have hd := h _ ha hb _ hc (by
    filter_upwards [phase_tend_zero.eventually (hy.and (hm.near 0))] with p hp
    simp only [reflectPhase] at hp
    simp only [glass,reverseFamily,starRingEnd_self_apply,unitInterval.symm_zero,hp.1,hp.2])
  unfold tipOf at hd
  simp only [unitInterval.symm_zero] at hd
  exact (JoinedNear.from_flip (y := tipOf W 1) hd).end_eq ((hm.near 0).mono fun _ he => he.symm)

end LeanLibrary.EscapePaths
