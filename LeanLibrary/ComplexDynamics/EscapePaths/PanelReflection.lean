module

public import LeanLibrary.ComplexDynamics.EscapePaths.PanelCore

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


theorem trip_conj (h : Trip (mirror F) (angleMirror a) k v p) :
    Trip F a k (conj v) (conj p) := by
  have he (n : ℕ) :
      (twist F (turn a))^[n] (conj v) =
        conj ((twist (mirror F) (turn (angleMirror a)))^[n] v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,← reflected_map]
      simp only [mirror,starRingEnd_self_apply]
  refine ⟨by rw [he,h.last],fun i hi => ?_⟩
  rw [he]
  simpa only [FixedPointSplitting.localDisk,mem_ball_zero_iff,norm_conj] using h.stays i hi

theorem normalize_mirror_value (F : ℂ → ℂ) (v : ℂ) :
    normalizeValue F (conj v) = conj (normalizeValue (mirror F) v) := by
  simp [normalizeValue,mirror,ReflectedLift.value_real]

theorem cylinder_conj (hs : SheetVertex.Sign s) (w : ℂ) :
    cylinder (-s) (conj w) = conj (cylinder s w) := by
  have hh : conj kappa = -kappa := by simp [kappa,map_ofNat]
  have hr : conj s = s := by rcases hs with rfl|rfl <;> simp
  simp only [cylinder,CylinderProjection.factor,← Complex.exp_conj,map_mul,map_neg,hh,hr]
  ring_nf

theorem Calibration.signed_cross (e : Calibration) (h : Based F S)
    (ha : a ∈ ball (0:ℂ) e.scale) (hb : LiftSeam.sector a)
    (hs : SheetVertex.Sign s) (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (SignedFamily.base e.restriction F S a s) v‖ < e.edge) :
    ∃ z w, |a⁻¹.re|-10006*e.time ≤ z.re ∧ z.re+2 ≤ |a⁻¹.re|-e.loss+1 ∧
      w ∈ CubicLog.strip ∧
      Trip F a e.time (surface e.strip F S a s z) (surface e.strip F S a s w) ∧
      turn (-LocatedReturn.angle F a s)*cylinder (SignedFatouSheet.orient a s) z = v ∧
      cylinder (SignedFatouSheet.orient a s) w = normalizeValue (SignedFamily.base e.restriction F S a s) v := by
  obtain ⟨hn,hs'⟩ := hb
  by_cases hr : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re]; exact div_nonneg hr.le (normSq_nonneg _)
    rw [abs_of_pos hr] at hs'
    simp only [surface,SignedFamily.base,SignedFatouSheet.orient,ite_eq_left hr,abs_of_nonneg hh] at hp ⊢
    exact e.cross h ⟨ha,hn,hs'⟩ hs hv hd hp
  have hh : a⁻¹.re ≤ 0 := by
    rw [inv_re]; exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (normSq_nonneg _)
  rw [abs_of_nonpos (le_of_not_gt hr)] at hs'
  have hu : e.right (angleMirror a) :=
    ⟨by simpa [angleMirror,mem_ball_zero_iff] using ha,
      by simpa [angleMirror] using hn,by simpa [angleMirror] using hs'⟩
  have hw := (e.valid.base (mirror_based h) hu.1 hu.2.1 hu.2.2 hs).1.window_mem
  have hw' := mirror_window hw
  rw [mirror_twice_angle] at hw'
  simp only [surface,SignedFamily.base,SignedFatouSheet.orient,ite_eq_right hr,
    SignedFamily.opposite,abs_of_nonpos hh] at hp ⊢
  obtain ⟨z,w,hz,hz',hm,ht,hx,hy⟩ := e.cross (mirror_based h) hu hs
    (show conj v ≠ 0 from by simpa using hv)
    (by rw [← ReflectedLift.value_real,← map_mul,norm_conj]; exact hd)
    (by rw [normalize_mirror_value,norm_conj]; exact hp)
  rw [mirror_reciprocal] at hz hz'
  refine ⟨conj z,conj w,hz,hz',hm,?_,?_,?_⟩
  · simpa only [mirror,starRingEnd_self_apply] using trip_conj ht
  · rw [cylinder_conj hs,← starRingEnd_self_apply (R := ℂ) v,← hx,map_mul,
      mirror_angle h.base hw',mirror_rotation]
    simp [angleMirror]
  rw [cylinder_conj hs,hy,normalize_mirror_value,starRingEnd_self_apply]

end LeanLibrary.EscapePaths
