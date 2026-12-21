module

public import LeanLibrary.ComplexDynamics.EscapePaths.CylinderRead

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


theorem Selection.signed_small (o : Selection) (hσ : SheetVertex.Sign s) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a)
    (hw : w ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1)) :
    ‖turn a * surface o.strip F S a s w‖ ≤ 1/5 := by
  obtain ⟨hn,hs'⟩ := hs
  by_cases hr : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re]; exact div_nonneg hr.le (normSq_nonneg _)
    rw [abs_of_pos hr] at hs'
    rw [abs_of_nonneg hh] at hw
    simp only [surface,ite_eq_left hr]
    exact (o.signed_normal hσ hb ha hn hs').small _ hw
  have hh : a⁻¹.re ≤ 0 := by
    rw [inv_re]; exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (normSq_nonneg _)
  rw [abs_of_nonpos (le_of_not_gt hr)] at hs'
  have hu := o.signed_normal hσ (mirror_based hb) (a := angleMirror a)
    (by simpa [angleMirror,mem_ball_zero_iff] using ha)
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hs')
  have hm : conj w ∈ OrbitComparison.band ((angleMirror a)⁻¹.re-o.loss+1) := by
    rw [mirror_reciprocal,← abs_of_nonpos hh]
    exact ⟨by simpa [AttractingSector.target] using hw.1,by simpa using hw.2⟩
  have he := hu.small _ hm
  rw [← mirror_rotation,norm_mul,norm_conj] at he
  simpa only [surface,ite_eq_right hr,SignedFamily.opposite,mirror,norm_mul,norm_conj] using he

theorem Selection.parent_small (o : Selection) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a)
    (hw : w ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1)) :
    ‖turn a * surface o.strip F S a (-1) w‖ ≤ 1/5 :=
  o.signed_small (Or.inr rfl) hb ha hs hw

theorem Stage.Valid.size (h : u₀.Valid t) (hw : w ∈ u₀.band t) :
    turn (u₀.angle t) * u₀.inverseFatou t w / criticalValue ∈ closedBall (0:ℂ) 2 := by
  have hb : ‖turn (u₀.angle t) * u₀.inverseFatou t w‖ ≤ 1/5 :=
    o.parent_small h.parent_based (ball_subset_ball o.valid.fits h.small) h.sector hw
  rw [mem_closedBall_zero_iff,norm_div,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith

def Stage.Fits (f : Stage o d) (t : ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) 2, F z = f.parentMap (f.angle t,z)

theorem Parent.fits (h : ∀ n, Parent (f₀ n) (f₁ n))
    (hp : StageLimit f₀ g S) (hc : StageLimit f₁ g₂ S₂)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hg : Family F D G) (he : Matches f₀ G)
    (a : ℂ) :
    ∀ᶠ p in nearby a, (f₁ p.1).Fits p.2 (frozen G p.1 ((f₁ p.1).angle p.2)) := by
  filter_upwards [tendsto_fst.eventually
    (hp.agreement hs hd hg he zero_le_one (by norm_num : (0:ℝ) ≤ 2) (by norm_num)),
    (Stage.angle_zero hc.large a).eventually (closedBall_mem_nhds _ zero_lt_one)]
      with p hn hx z hz
  rw [(h p.1).map]
  exact hn (show ((f₁ p.1).angle p.2,z) ∈ _ ×ˢ _ from ⟨hx,hz⟩)

end LeanLibrary.EscapePaths
