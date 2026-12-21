module

public import LeanLibrary.ComplexDynamics.EscapePaths.FiniteFlow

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


theorem Flow.representative (hs : s*s = 1) (hv : v = target (s*w+c))
    (h : Flow (a,v) Zₙ c) :
    ∃ Wₙ, Flow (a,v) Wₙ w ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v),
      target (s * Wₙ p.1 p.2 + Zₙ p.1 p.2) = p.2.2 := by
  obtain ⟨A,R,ha⟩ := local_log (show v ≠ 0 by rw [hv]; exact Complex.exp_ne_zero _)
  have he := ha.right v (mem_closedBall_self ha.pos.le)
  obtain ⟨m,hm⟩ := target_diff (hv.symm.trans he.symm)
  let Wₙ (n : ℕ) (u : ℂ × ℂ) := s*(A u.2 + m - Zₙ n u)
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (atTop ×ˢ 𝓝 (a,v)) (𝓝 v) :=
    continuousAt_snd.tendsto.comp tendsto_snd
  have hh := ht.eventually (closedBall_mem_nhds _ ha.pos)
  refine ⟨Wₙ,⟨?_,?_⟩,?_⟩
  · filter_upwards [hh,h.hol] with p hp hz
    exact analyticAt_const.fun_mul
      ((((ha.hol _ hp).comp (f := Prod.snd) analyticAt_snd).fun_add analyticAt_const).fun_sub hz)
  · have hl := ((((ha.hol v (mem_closedBall_self ha.pos.le)).continuousAt.tendsto.comp
      ht).add_const (m:ℂ)).sub h.lim).const_mul s
    rw [← hm,add_sub_cancel_right,← mul_assoc,hs,one_mul] at hl
    exact hl
  filter_upwards [hh] with p hp
  unfold Wₙ
  rw [← mul_assoc,hs,one_mul,sub_add_cancel,target_shift,ha.right _ hp]

theorem Flow.project (h : Flow (a,v) Zₙ z) (s : ℂ) :
    Flow (a,v) (fun n p => turn p.1 * target (s*Zₙ n p)) (turn a * target (s*z)) := by
  refine ⟨?_,((turn_deriv a).continuousAt.tendsto.comp (phase_flow a v).lim).mul
    ((target_analytic _).continuousAt.tendsto.comp (h.lim.const_mul s))⟩
  filter_upwards [h.hol] with p hp
  exact ((turn_jet.1 _ (mem_univ _)).comp (f := Prod.fst) analyticAt_fst).fun_mul
    ((target_analytic _).comp (f := fun z => s*Zₙ p.1 z) (analyticAt_const.fun_mul hp))

theorem StageLimit.representative (h : StageLimit f₀ g S) (ho : OffsetLimit f₀ c)
    (a : ℂ) (hv : v = target ((f₀ 0).direction*w+c)) :
    ∃ Wₙ, Flow (a,v) Wₙ w ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v),
      target ((f₀ p.1).direction * Wₙ p.1 p.2 + (f₀ p.1).offset p.2.1) = p.2.2 := by
  have hh := Flow.cast (B := fun n => (f₀ n).offset) (ho a)
    ((Stage.angle_analytic h.large a).mono fun _ he => he.2) v
  obtain ⟨Wₙ,hw,hv⟩ := Flow.representative (f₀ 0).sq hv hh
  exact ⟨Wₙ,hw,hv.mono fun p hp => by rw [h.orientation]; exact hp⟩

end LeanLibrary.EscapePaths
