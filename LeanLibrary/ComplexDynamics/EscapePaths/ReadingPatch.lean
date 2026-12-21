module

public import LeanLibrary.ComplexDynamics.EscapePaths.CoreReading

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


theorem History.stable (h : History F D v p k) (ho : IsOpen D)
    (hf : AnalyticOnNhd ℂ F D) :
    AnalyticAt ℂ (F^[k]) v ∧ ∀ᶠ u in 𝓝 v, History F D u (F^[k] u) k := by
  induction k generalizing v with
  | zero => exact ⟨analyticAt_id,Eventually.of_forall fun _ => ⟨by simp,rfl⟩⟩
  | succ k ih =>
    obtain ⟨ha,he⟩ := ih h.drop
    have hu := hf _ h.start
    refine ⟨ha.comp hu,?_⟩
    filter_upwards [ho.eventually_mem h.start,hu.continuousAt.eventually he] with z hz hh
    refine ⟨?_,rfl⟩
    rintro (_|i) hi
    · exact hz
    rw [iterate_succ_apply]
    exact hh.inside i (by omega)

theorem signed_section (hs : s*s = 1) (hv : v = target (s*w+c)) :
    ∃ B, AnalyticAt ℂ B v ∧ B v = w ∧ ∀ᶠ u in 𝓝 v, u = target (s*B u+c) := by
  obtain ⟨A,R,ha⟩ := local_log (show v ≠ 0 by rw [hv]; exact Complex.exp_ne_zero _)
  have he := ha.right v (mem_closedBall_self ha.pos.le)
  obtain ⟨m,hm⟩ := target_diff (hv.symm.trans he.symm)
  refine ⟨fun u => s*(A u + m - c),analyticAt_const.fun_mul
    (((ha.hol _ (mem_closedBall_self ha.pos.le)).fun_add analyticAt_const).fun_sub analyticAt_const),
    by dsimp only; rw [← hm,add_sub_cancel_right,← mul_assoc,hs,one_mul],?_⟩
  filter_upwards [closedBall_mem_nhds v ha.pos] with u hu
  rw [← mul_assoc,hs,one_mul,sub_add_cancel,target_shift,ha.right _ hu]

theorem recorded.patch (h : recorded F D Y U L s c v p)
    (hs : s*s = 1) (ho : IsOpen D) (hf : AnalyticOnNhd ℂ F D)
    (hy : AnalyticOnNhd ℂ Y (outlet L)) (hu : AnalyticOnNhd ℂ U inlet)
    (hi : InjOn U inlet) :
    ∃ B, AnalyticAt ℂ B v ∧ B v = p ∧ ∀ᶠ x in 𝓝 v, recorded F D Y U L s c x (B x) := by
  obtain ⟨w,hw,z,hz,k,hv,hk,rfl⟩ := h
  obtain ⟨A,ha,he,ht⟩ := signed_section hs hv
  obtain ⟨h₁,h₂⟩ := hk.stable ho hf
  let X := F^[k] ∘ Y ∘ A
  have hX : AnalyticAt ℂ X v := h₁.comp_of_eq
    ((hy _ hw).comp_of_eq ha he) (by simp [he])
  have heq : X v = U z := by simp [X,he,hk.value]
  have hZ := hu z hz
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hZ).mp
    ⟨inlet,inlet_open.mem_nhds hz,hi⟩
  let B := hZ.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ t in 𝓝 z, B (U t) = t := hZ.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ y in 𝓝 (U z), U (B y) = y := hZ.hasStrictDerivAt.eventually_right_inverse hd
  have hb : AnalyticAt ℂ (B ∘ X) v := (hZ.analyticAt_localInverse hd).comp_of_eq hX heq
  have he' : (B ∘ X) v = z := by rw [comp_apply,heq,hl.self_of_nhds]
  have hy' : Tendsto (Y ∘ A) (𝓝 v) (𝓝 (Y w)) := by
    rw [← he]; exact ((hy _ (by rwa [he])).comp ha).continuousAt
  have h₃ : IsOpen (outlet L) := isOpen_lt continuous_re continuous_const
  refine ⟨fun x => target (s*((B ∘ X) x)),(target_analytic _).comp
    (f := fun x => s*((B ∘ X) x)) (analyticAt_const.fun_mul hb),by change target (s*((B ∘ X) v)) = _; rw [he'],?_⟩
  filter_upwards [ht,ha.continuousAt.eventually (h₃.eventually_mem (he.symm ▸ hw)),
    hb.continuousAt.eventually (inlet_open.eventually_mem (he'.symm ▸ hz)),
    hy'.eventually h₂,hX.continuousAt.eventually (heq.symm ▸ hr)] with x hx hwa hzb hF hr'
  exact ⟨A x,hwa,(B ∘ X) x,hzb,k,hx,⟨hF.inside,hr'.symm⟩,rfl⟩

end LeanLibrary.EscapePaths
