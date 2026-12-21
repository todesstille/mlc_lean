module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginLimit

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

theorem Origin.eventually_room (hf : Divergent (fun n => (f₄ n).child.toFrame)) (a : ℂ) :
    ∀ᶠ p in nearby a, (f₄ p.1).Room ∧ p.2 ∈ ball (0:ℂ) (f₄ p.1).width := by
  filter_upwards [tendsto_fst.eventually (Origin.room hf),
    tendsto_fst.eventually ((Origin.growing hf).eventually (eventually_gt_atTop (‖a‖+1))),
    tendsto_snd.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith) |>
      continuous_norm.continuousAt.preimage_mem_nhds)] with p hp hv hz
  exact ⟨hp,mem_ball_zero_iff.mpr (lt_trans (show ‖p.2‖ < ‖a‖+1 from hz) hv)⟩

theorem OriginLimit.orientation (h : OriginLimit f₄ g S) (n : ℕ) :
    (f₄ n).direction = (f₄ 0).direction := by
  simp only [Origin.direction]
  rw [show ((f₄ n).child.ang 0).num = ((f₄ 0).child.ang 0).num from h.signs n 0 (by decide)]

theorem Origin.angle_zero (hf : Divergent (fun n => (f₄ n).child.toFrame)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (f₄ p.1).angle p.2) (nearby a) (𝓝 0) := by
  have hw := (Origin.growing hf).comp (tendsto_fst (g := 𝓝 a))
  have hi : Tendsto (fun p : ℕ × ℂ => ‖((f₄ p.1).angle p.2)⁻¹‖) (nearby a) atTop := by
    refine tendsto_atTop_mono' _ ?_ hw
    filter_upwards [Origin.eventually_room hf a] with p hp
    have hu := mem_ball_zero_iff.mp hp.2
    have he := norm_sub_norm_le ((f₄ p.1).digit:ℂ) p.2
    rw [norm_intCast] at he
    rw [Origin.recip]
    simp only [comp_apply,width] at hu ⊢
    linarith [abs_nonneg ((f₄ p.1).digit:ℝ)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact hi.inv_tendsto_atTop.congr' (Eventually.of_forall fun p => by simp)

def Origin.flight (f : Origin o) (t : ℂ) := -f.direction * (f.angle t)⁻¹

def Origin.clock (f : Origin o) (t w : ℂ) :=
  if 0 < (f.angle t).re then -w else w

def Origin.offset (_f : Origin o) (_t : ℂ) : ℂ := 0

theorem Origin.sq (f : Origin o) : f.direction * f.direction = 1 := by
  rcases f.sign_direction with h|h <;> simp [h]

theorem Origin.Room.side (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width) :
    (0 < (u₁.angle t).re ∧ u₁.direction = -1) ∨
    ((u₁.angle t).re < 0 ∧ u₁.direction = 1) := by
  have hv := (abs_re_le_norm t).trans_lt (mem_ball_zero_iff.mp ht)
  rw [width,u₁.absolute] at hv
  have hn := normSq_pos.mpr (h.valid ht).sector.1
  have he := congrArg Complex.re (u₁.recip t)
  rw [u₁.digit_eq,sub_re,inv_re] at he
  rcases u₁.sign_direction with hs|hs
  · right; refine ⟨?_,hs⟩
    simp only [hs,neg_mul,one_mul,neg_re,natCast_re] at he
    by_contra! hne
    linarith [(abs_lt.mp hv).1,div_nonneg hne hn.le,abs_nonneg t.re]
  left; refine ⟨?_,hs⟩
  simp only [hs,neg_neg,one_mul,natCast_re] at he
  by_contra! hne
  linarith [(abs_lt.mp hv).2,div_nonpos_of_nonpos_of_nonneg hne hn.le,abs_nonneg t.re]

theorem Origin.Room.forward (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width) :
    (u₁.flight t).re = |(u₁.angle t)⁻¹.re| ∧
      ∀ w, u₁.clock t w = u₁.direction * w := by
  rcases h.side ht with ⟨hp,he⟩|⟨hp,he⟩
  · simp [flight,clock,hp,he,inv_re,abs_of_nonneg (div_nonneg hp.le (normSq_nonneg _))]
  simp [flight,clock,hp.not_gt,he,inv_re,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hp.le (normSq_nonneg _))]

theorem Origin.Room.flight (h : u₁.Room) :
    AnalyticOnNhd ℂ u₁.flight (ball 0 u₁.width) :=
  fun _ ht => analyticAt_const.fun_mul ((h.angle _ ht).inv (h.valid ht).sector.1)

theorem Origin.Room.long (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width) :
    u₁.width ≤ (u₁.flight t).re := by
  have hu := (abs_re_le_norm t).trans_lt (mem_ball_zero_iff.mp ht)
  rw [(h.forward ht).1,u₁.recip,sub_re,intCast_re]
  have hv := abs_sub ((u₁.digit:ℝ) - t.re) (-t.re)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at hv
  linarith [show |(u₁.digit:ℝ)| = 4*u₁.width by rw [Origin.width]; ring,h.1]

theorem Origin.long_flight (hf : Divergent (fun n => (f₄ n).child.toFrame)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => ((f₄ p.1).flight p.2).re) (nearby a) atTop :=
  tendsto_atTop_mono' _ ((Origin.eventually_room hf a).mono fun _ hp => hp.1.long hp.2)
    ((Origin.growing hf).comp tendsto_fst)

end LeanLibrary.EscapePaths
