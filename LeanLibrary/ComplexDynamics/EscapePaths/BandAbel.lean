module

public import LeanLibrary.ComplexDynamics.EscapePaths.SignedClock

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}


open LeanLibrary.SectorReflection
open scoped ComplexConjugate

theorem Selection.signed_normal (o : Selection) (hσ : SheetVertex.Sign s) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) :
    NormalizedTransit.Normalized F a (a⁻¹.re-o.loss+1) (o.strip F S a s) := by
  obtain ⟨_,_,_,x⟩ := o.valid.pick.data _ _ hb _ ha hn hr s hσ
  obtain ⟨_,hf,_⟩ := x.panel.atlas
  exact hf.normal

theorem Selection.parent_normal (o : Selection) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) :
    NormalizedTransit.Normalized F a (a⁻¹.re-o.loss+1) (o.strip F S a (-1)) :=
  o.signed_normal (Or.inr rfl) hb ha hn hr

theorem Selection.signed_step (o : Selection) (hσ : SheetVertex.Sign s) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a)
    (hw : w ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1))
    (hw' : w+1 ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1)) :
    twist F (turn a) (surface o.strip F S a s w) = surface o.strip F S a s (w+1) := by
  obtain ⟨hn,hs'⟩ := hs
  by_cases hr : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re]; exact div_nonneg hr.le (normSq_nonneg _)
    rw [abs_of_pos hr] at hs'
    rw [abs_of_nonneg hh] at hw hw'
    simp only [surface,ite_eq_left hr]
    exact ((o.signed_normal hσ hb ha hn hs').abel _ hw _ hw').mpr rfl
  have hh : a⁻¹.re ≤ 0 := by
    rw [inv_re]; exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (normSq_nonneg _)
  rw [abs_of_nonpos (le_of_not_gt hr)] at hs'
  have hu := o.signed_normal hσ (mirror_based hb) (a := angleMirror a)
    (by simpa [angleMirror,mem_ball_zero_iff] using ha)
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hs')
  have hm (x : ℂ) (hx : x ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1)) :
      conj x ∈ OrbitComparison.band ((angleMirror a)⁻¹.re-o.loss+1) := by
    rw [mirror_reciprocal,← abs_of_nonpos hh]
    exact ⟨by simpa [AttractingSector.target] using hx.1,by simpa using hx.2⟩
  have he := (hu.abel _ (hm w hw) _ (hm _ hw')).mpr (by simp)
  rw [← reflected_map] at he
  simp only [surface,ite_eq_right hr,SignedFamily.opposite,mirror]
  simpa only [mirror,starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) he

theorem Selection.parent_step (o : Selection) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a)
    (hw : w ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1))
    (hw' : w+1 ∈ OrbitComparison.band (|a⁻¹.re|-o.loss+1)) :
    twist F (turn a) (surface o.strip F S a (-1) w) = surface o.strip F S a (-1) (w+1) :=
  o.signed_step (Or.inr rfl) hb ha hs hw hw'

theorem Stage.Valid.abel (h : u₀.Valid t)
    (hw : w ∈ u₀.band t) (hw' : w+1 ∈ u₀.band t) :
    twist (u₀.family (u₀.angle t)) (turn (u₀.angle t)) (u₀.inverseFatou t w) =
      u₀.inverseFatou t (w+1) :=
  o.parent_step (u₀.control.model.disk.based _
    (ball_subset_ball (half_le_self o.valid.radius.pos.le) h.small))
    (ball_subset_ball o.valid.fits h.small) h.sector hw hw'

end LeanLibrary.EscapePaths
