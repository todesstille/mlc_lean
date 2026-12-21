module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginGerm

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

theorem upper_right {v : Origin e.selection} (h : v.Room)
    (ht : t ∈ ball (0:ℂ) v.width) (hs : v.direction = -1) :
    e.right (v.angle t) ∧ 0 < (v.angle t).re := by
  have hh : 0 < (v.angle t).re :=
    ((h.side ht).resolve_right (fun k => by rw [hs] at k; norm_num at k)).1
  obtain ⟨hn,hb⟩ := (h.valid ht).sector
  rw [abs_of_pos hh] at hb
  exact ⟨⟨ball_subset_ball e.selection.valid.fits (h.valid ht).small,hn,hb⟩,hh⟩

theorem OriginLimit.right_outlet (h : OriginLimit f₅ g₂ S₂) (hr : (f₅ 0).direction = -1)
    (hp : OriginGerm f₅ F) (hb : Based F S) (hu : RegularOrbit.Reference F U)
    (hg : Canonical e F U g) : OriginOutlet f₅ (outValue g) := by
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
      e.right (A n) ∧ 0 < (A n).re := by
    filter_upwards [he.eventually (Origin.eventually_room (f₄ := f₅) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,upper_right hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (A n)⁻¹.re) atTop atTop := by
    apply ((Origin.long_flight (f₄ := f₅) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₅ (φ n)).flight (T n)).re = _
      rw [Origin.flight,h.orientation,hr,neg_neg,one_mul]
  have hw' : w+1 ∈ outlet (1-e.loss) := by
    change w.re < -e.loss at hw
    change (w+1).re < 1-e.loss; rw [add_re,one_re]; linarith
  have hh := hg.exit_signed (P₀ := fun n => (f₅ (φ n)).family (A n))
    (S₀ := fun n => (f₅ (φ n)).domain (A n)) (a₀ := A) hb hu ht (hs.mono fun _ k => ⟨k.1,k.2.1⟩)
    (hp φ hy.fst A ha) hw' (show SheetVertex.Sign 1 from Or.inl rfl)
  have hl := hh.eval (u := id) (v := fun n => (y n).2.2+1) tendsto_id
    (hy.snd.snd_nhds.add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul hl).div_const criticalValue
  rw [one_mul] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₅ (φ n)).repelling (T n,(y n).2.2)
  have hpos : 0 < ((f₅ (φ n)).angle (T n)).re := hn.2.2
  simp only [Origin.repelling,Origin.inverseFatou,surface,ite_eq_left hpos,
    Origin.endTime,Origin.flight,h.orientation,hr,neg_neg,one_mul]
  rfl

theorem OriginLimit.right_inlet (h : OriginLimit f₅ g₂ S₂) (hr : (f₅ 0).direction = -1)
    (hp : OriginGerm f₅ F) (hb : Based F S) (hu : RegularOrbit.Reference F U)
    : OriginInlet f₅ (outValue U) := by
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
      e.right (A n) ∧ 0 < (A n).re := by
    filter_upwards [he.eventually (Origin.eventually_room (f₄ := f₅) h.large a)] with n hn
    exact ⟨(hn.1.valid hn.2).parent_based,upper_right hn.1 hn.2
      ((h.orientation _).trans hr)⟩
  have ht : Tendsto (fun n => (A n)⁻¹.re) atTop atTop := by
    apply ((Origin.long_flight (f₄ := f₅) h.large a).comp he).congr'
    exact Eventually.of_forall fun n => by
      change ((f₅ (φ n)).flight (T n)).re = _
      rw [Origin.flight,h.orientation,hr,neg_neg,one_mul]
  have hw' : 1 < (w+1).re := by simp [hw]
  have hh := e.inlet (P₀ := fun n => (f₅ (φ n)).family (A n))
    (S₀ := fun n => (f₅ (φ n)).domain (A n)) (a₀ := A) hb hu ht (hs.mono fun _ k => ⟨k.1,k.2.1⟩)
    (hp φ hy.fst A ha) hw' (show SheetVertex.Sign 1 from Or.inl rfl)
  have hl := hh.eval (u := id) (v := fun n => (y n).2.2+1) tendsto_id
    (hy.snd.snd_nhds.add_const 1)
  have hx := (turn_deriv 0).continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at hx
  have hk := (hx.mul hl).div_const criticalValue
  rw [one_mul] at hk
  apply hk.congr'
  filter_upwards [hs] with n hn
  change _ = (f₅ (φ n)).attracting (T n,(y n).2.2)
  have hpos : 0 < ((f₅ (φ n)).angle (T n)).re := hn.2.2
  simp only [Origin.attracting,Origin.inverseFatou,surface,ite_eq_left hpos]
  rfl

end LeanLibrary.EscapePaths
