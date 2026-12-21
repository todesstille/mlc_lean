module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginRight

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

theorem upper_left {v : Origin e.selection} (h : v.Room)
    (ht : t ∈ ball (0:ℂ) v.width) (hs : v.direction = 1) :
    e.right (angleMirror (v.angle t)) ∧ (v.angle t).re < 0 := by
  have hh : (v.angle t).re < 0 :=
    ((h.side ht).resolve_left (fun k => by rw [hs] at k; norm_num at k)).1
  obtain ⟨hn,hb⟩ := (h.valid ht).sector
  rw [abs_of_neg hh] at hb
  have ha := ball_subset_ball e.selection.valid.fits (h.valid ht).small
  exact ⟨⟨by simpa [angleMirror,mem_ball_zero_iff,Calibration.selection] using ha,
    by simpa [angleMirror] using hn,by simpa [angleMirror] using hb⟩,hh⟩

theorem OriginLimit.left_outlet (h : OriginLimit f₅ g₂ S₂) (hr : (f₅ 0).direction = 1)
    (hp : OriginGerm f₅ F) (hb : Based F S) (hu : RegularOrbit.Reference (mirror F) U)
    (hg : Canonical e (mirror F) U g) : OriginOutlet f₅ (mirror (outValue g)) := by
  intro a w hw
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let φ (n : ℕ) := (y n).1
  let T (n : ℕ) := (y n).2.1
  let A (n : ℕ) := (f₅ (φ n)).angle (T n)
  have he : Tendsto (fun n => (φ n,T n)) atTop (nearby a) :=
    hy.fst.prodMk hy.snd.fst_nhds
  have ha := (Origin.angle_zero (f₄ := f₅) h.large a).comp he
  simp only [comp_def] at ha
  have hs : ∀ᶠ n in atTop, Based ((f₅ (φ n)).family (A n)) ((f₅ (φ n)).domain (A n)) ∧
      e.right (angleMirror (A n)) ∧ (A n).re < 0 := by
    filter_upwards [he.eventually (Origin.eventually_room (f₄ := f₅) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,upper_left hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (angleMirror (A n))⁻¹.re) atTop atTop := by
    apply ((Origin.long_flight (f₄ := f₅) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₅ (φ n)).flight (T n)).re = (angleMirror (A n))⁻¹.re
      rw [Origin.flight,h.orientation,hr,neg_one_mul,neg_re,mirror_reciprocal]
  have hw' : conj w+1 ∈ outlet (1-e.loss) := by
    change w.re < -e.loss at hw
    change (conj w+1).re < 1-e.loss; rw [add_re,one_re,conj_re]; linarith
  have hh := hg.exit_signed (P₀ := fun n => mirror ((f₅ (φ n)).family (A n)))
    (S₀ := fun n => reflectSet ((f₅ (φ n)).domain (A n))) (a₀ := fun n => angleMirror (A n))
    (mirror_based hb) hu ht (hs.mono fun _ k => ⟨mirror_based k.1,k.2.1⟩)
    (fun _ hz => hp.reflected (φ := φ) (a₀ := A) hy.fst ha hz) hw' (show SheetVertex.Sign 1 from Or.inl rfl)
  have hl := hh.eval (u := id) (v := fun n => conj (y n).2.2+1) tendsto_id
    ((continuous_conj.continuousAt.tendsto.comp hy.snd.snd_nhds).add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul (continuous_conj.continuousAt.tendsto.comp hl)).div_const criticalValue
  rw [one_mul,← ReflectedLift.value_real,← map_div₀] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₅ (φ n)).repelling (T n,(y n).2.2)
  have hpos : ¬ 0 < ((f₅ (φ n)).angle (T n)).re := hn.2.2.not_gt
  simp only [Origin.repelling,Origin.inverseFatou,surface,ite_eq_right hpos,mirror,
    SignedFamily.opposite,Origin.endTime,Origin.flight,h.orientation,hr,neg_one_mul,
    comp_apply,id_eq,map_add,map_one,map_neg,map_inv₀,angleMirror,inv_neg,
    ReflectedLift.value_real]
  rfl

theorem OriginLimit.left_inlet (h : OriginLimit f₅ g₂ S₂) (hr : (f₅ 0).direction = 1)
    (hp : OriginGerm f₅ F) (hb : Based F S) (hu : RegularOrbit.Reference (mirror F) U)
    : OriginInlet f₅ (mirror (outValue U)) := by
  intro a w hw
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let φ (n : ℕ) := (y n).1
  let T (n : ℕ) := (y n).2.1
  let A (n : ℕ) := (f₅ (φ n)).angle (T n)
  have he : Tendsto (fun n => (φ n,T n)) atTop (nearby a) :=
    hy.fst.prodMk hy.snd.fst_nhds
  have ha := (Origin.angle_zero (f₄ := f₅) h.large a).comp he
  simp only [comp_def] at ha
  have hs : ∀ᶠ n in atTop, Based ((f₅ (φ n)).family (A n)) ((f₅ (φ n)).domain (A n)) ∧
      e.right (angleMirror (A n)) ∧ (A n).re < 0 := by
    filter_upwards [he.eventually (Origin.eventually_room (f₄ := f₅) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,upper_left hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (angleMirror (A n))⁻¹.re) atTop atTop := by
    apply ((Origin.long_flight (f₄ := f₅) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₅ (φ n)).flight (T n)).re = (angleMirror (A n))⁻¹.re
      rw [Origin.flight,h.orientation,hr,neg_one_mul,neg_re,mirror_reciprocal]
  have hw' : 1 < (conj w+1).re := by simp [hw]
  have hh := e.inlet (P₀ := fun n => mirror ((f₅ (φ n)).family (A n)))
    (S₀ := fun n => reflectSet ((f₅ (φ n)).domain (A n))) (a₀ := fun n => angleMirror (A n))
    (mirror_based hb) hu ht (hs.mono fun _ k => ⟨mirror_based k.1,k.2.1⟩)
    (fun _ hz => hp.reflected (φ := φ) (a₀ := A) hy.fst ha hz) hw' (show SheetVertex.Sign 1 from Or.inl rfl)
  have hl := hh.eval (u := id) (v := fun n => conj (y n).2.2+1) tendsto_id
    ((continuous_conj.continuousAt.tendsto.comp hy.snd.snd_nhds).add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul (continuous_conj.continuousAt.tendsto.comp hl)).div_const criticalValue
  rw [one_mul,← ReflectedLift.value_real,← map_div₀] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₅ (φ n)).attracting (T n,(y n).2.2)
  have hpos : ¬ 0 < ((f₅ (φ n)).angle (T n)).re := hn.2.2.not_gt
  simp only [Origin.attracting,Origin.inverseFatou,surface,ite_eq_right hpos,mirror,
    SignedFamily.opposite,
    comp_apply,id_eq,map_add,map_one,angleMirror,
    ReflectedLift.value_real]
  rfl

end LeanLibrary.EscapePaths
