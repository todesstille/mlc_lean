module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletLimit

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

theorem StageLimit.right_inlet (h : StageLimit f₂ g₂ S₂) (hr : (f₂ 0).direction = 1)
    (hp : ParentGerm f₂ F) (hb : Based F S) (hu : RegularOrbit.Reference F U)
    : InletLimit f₂ (outValue U) := by
  intro a w hw
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let φ (n : ℕ) := (y n).1
  let T (n : ℕ) := (y n).2.1
  let A (n : ℕ) := (f₂ (φ n)).angle (T n)
  have he : Tendsto (fun n => (φ n,T n)) atTop (nearby a) :=
    hy.fst.prodMk hy.snd.fst_nhds
  have ha := (Stage.angle_zero (f₀ := f₂) h.large a).comp he
  simp only [comp_def] at ha
  have hs : ∀ᶠ n in atTop, Based ((f₂ (φ n)).family (A n)) ((f₂ (φ n)).domain (A n)) ∧
      e.right (A n) ∧ 0 < (A n).re := by
    filter_upwards [he.eventually (Stage.eventually_room (f₀ := f₂) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,calibrated_right hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (A n)⁻¹.re) atTop atTop := by
    apply ((Stage.long_flight (f₀ := f₂) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₂ (φ n)).flight (T n)).re = _
      rw [Stage.flight,h.orientation,hr,one_mul]
  have hw' : 1 < (w+1).re := by simp [hw]
  have hh := e.inlet (P₀ := fun n => (f₂ (φ n)).family (A n))
    (S₀ := fun n => (f₂ (φ n)).domain (A n)) (a₀ := A) hb hu ht (hs.mono fun _ k => ⟨k.1,k.2.1⟩)
    (hp φ hy.fst A ha) hw' (show SheetVertex.Sign (-1) from Or.inr rfl)
  have hl := hh.eval (u := id) (v := fun n => (y n).2.2+1) tendsto_id
    (hy.snd.snd_nhds.add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul hl).div_const criticalValue
  rw [one_mul] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₂ (φ n)).attracting (T n,(y n).2.2)
  have hpos : 0 < ((f₂ (φ n)).angle (T n)).re := hn.2.2
  simp only [Stage.attracting,Stage.inverseFatou,surface,ite_eq_left hpos]
  rfl

theorem StageLimit.left_inlet (h : StageLimit f₂ g₂ S₂) (hr : (f₂ 0).direction = -1)
    (hp : ParentGerm f₂ F) (hb : Based F S) (hu : RegularOrbit.Reference (mirror F) U)
    : InletLimit f₂ (mirror (outValue U)) := by
  intro a w hw
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let φ (n : ℕ) := (y n).1
  let T (n : ℕ) := (y n).2.1
  let A (n : ℕ) := (f₂ (φ n)).angle (T n)
  have he : Tendsto (fun n => (φ n,T n)) atTop (nearby a) :=
    hy.fst.prodMk hy.snd.fst_nhds
  have ha := (Stage.angle_zero (f₀ := f₂) h.large a).comp he
  simp only [comp_def] at ha
  have hs : ∀ᶠ n in atTop, Based ((f₂ (φ n)).family (A n)) ((f₂ (φ n)).domain (A n)) ∧
      e.right (angleMirror (A n)) ∧ (A n).re < 0 := by
    filter_upwards [he.eventually (Stage.eventually_room (f₀ := f₂) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,calibrated_left hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (angleMirror (A n))⁻¹.re) atTop atTop := by
    apply ((Stage.long_flight (f₀ := f₂) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₂ (φ n)).flight (T n)).re = (angleMirror (A n))⁻¹.re
      rw [Stage.flight,h.orientation,hr,neg_one_mul,neg_re,mirror_reciprocal]
  have hw' : 1 < (conj w+1).re := by simp [hw]
  have hh := e.inlet (P₀ := fun n => mirror ((f₂ (φ n)).family (A n)))
    (S₀ := fun n => reflectSet ((f₂ (φ n)).domain (A n))) (a₀ := fun n => angleMirror (A n))
    (mirror_based hb) hu ht (hs.mono fun _ k => ⟨mirror_based k.1,k.2.1⟩)
    (fun _ hz => hp.reflected (φ := φ) (a₀ := A) hy.fst ha hz) hw' (show SheetVertex.Sign (-1) from Or.inr rfl)
  have hl := hh.eval (u := id) (v := fun n => conj (y n).2.2+1) tendsto_id
    ((continuous_conj.continuousAt.tendsto.comp hy.snd.snd_nhds).add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul (continuous_conj.continuousAt.tendsto.comp hl)).div_const criticalValue
  rw [one_mul,← ReflectedLift.value_real,← map_div₀] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₂ (φ n)).attracting (T n,(y n).2.2)
  have hpos : ¬ 0 < ((f₂ (φ n)).angle (T n)).re := hn.2.2.not_gt
  simp only [Stage.attracting,Stage.inverseFatou,surface,ite_eq_right hpos,mirror,
    SignedFamily.opposite,
    comp_apply,id_eq,map_add,map_one,angleMirror,
    ReflectedLift.value_real]
  rfl


theorem StageLimit.inlet (h : StageLimit f₂ g₂ S₂) (hp : ParentGerm f₂ F) (hb : Based F S) :
    ∃ U, MarkedStrip.Parametrization F U ∧ InletLimit f₂ (outValue U) := by
  rcases (f₂ 0).sign_direction with hs|hs
  · obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hb.base
    exact ⟨U,hu.toParametrization,h.right_inlet hs hp hb hu⟩
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists (mirror_based hb).base
  exact ⟨mirror U,mirror_param hu.toParametrization,
    by rw [out_mirror]; exact h.left_inlet hs hp hb hu⟩

end LeanLibrary.EscapePaths
