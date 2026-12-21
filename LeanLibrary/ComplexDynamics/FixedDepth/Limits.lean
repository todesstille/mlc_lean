module

public import LeanLibrary.ComplexDynamics.FixedDepth.Extraction

/-! FixedDepth — Limits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedDepth

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ} {d : ℕ → ℤ} {w : ℕ → List ℤ} {M : ℕ} {φ : ℕ → ℕ}

theorem Regular.last (hw : Regular w) :
    (∃ W, ∀ t, w t = W) ∨ ∃ (L : ℕ → List ℤ) (d : ℕ → ℤ) (W : List ℤ),
      Regular L ∧ Escapes d ∧ ∀ t, w t = L t ++ d t::W := by
  induction hw with
  | nil => exact Or.inl ⟨[],fun _ => rfl⟩
  | @cons d w hd _ ih =>
    rcases ih with ⟨W,hW⟩|⟨L,u,W,hL,hu,h⟩
    · rcases hd with ⟨a,ha⟩|he
      · exact Or.inl ⟨a::W,by intro t;dsimp only;rw [ha,hW]⟩
      exact Or.inr ⟨fun _ => [],d,W,.nil,he,by intro t;dsimp only;rw [hW];rfl⟩
    exact Or.inr ⟨fun t => d t::L t,u,W,.cons hd hL,hu,by intro t;dsimp only;rw [h];rfl⟩

theorem Regular.first (hw : Regular w) :
    (∃ W, ∀ t, w t = W) ∨ ∃ (L : List ℤ) (d : ℕ → ℤ) (W : ℕ → List ℤ),
      Escapes d ∧ Regular W ∧ ∀ t, w t = L ++ d t::W t := by
  induction hw with
  | nil => exact Or.inl ⟨[],fun _ => rfl⟩
  | @cons d w hd ht ih =>
    rcases hd with ⟨a,ha⟩|he
    · rcases ih with ⟨W,hW⟩|⟨L,u,W,hu,hW,h⟩
      · exact Or.inl ⟨a::W,by intro t;dsimp only;rw [ha,hW]⟩
      exact Or.inr ⟨a::L,u,W,hu,hW,by intro t;dsimp only;rw [ha,h];rfl⟩
    exact Or.inr ⟨[],d,w,he,ht,fun _ => rfl⟩

theorem angle_small (hd : Escapes d) (hw : ∀ t, Valid (w t)) :
    Tendsto (fun t => offset (d t::w t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd.large (2+1/ε)] with t ht
  have he : ‖offset (w t)‖ < 1 := mem_ball_zero_iff.mp (center_inside (hw t))
  have hg := norm_sub_norm_le (d t:ℂ) (offset (w t))
  rw [norm_intCast] at hg
  have hu : ε⁻¹ < ‖(d t:ℂ)-offset (w t)‖ := by rw [← one_div];linarith
  rw [dist_zero_right,offset,ratio,Rat.cast_inv,Rat.cast_sub,Rat.cast_intCast,norm_inv]
  exact (inv_lt_comm₀ (lt_trans (by positivity) hu) hε).mpr hu

theorem Regular.leading (hw : Regular w) (hn : ∀ t, w t ≠ [])
    (hv : ∀ t, Valid (w t)) (ha : Tendsto (fun t => offset (w t)) atTop (𝓝 0)) :
    ∃ (d : ℕ → ℤ) (W : ℕ → List ℤ), Escapes d ∧ Regular W ∧ ∀ t, w t = d t :: W t := by
  cases hw with
  | nil => exact False.elim (hn 0 rfl)
  | @cons d w hd ht =>
    refine ⟨d,w,?_,ht,fun _ => rfl⟩
    rcases hd with ⟨b,hb⟩|he
    · have hp : 0 < (|(b:ℝ)|+1)⁻¹ := by positivity
      obtain ⟨t,h⟩ := (ha.eventually (ball_mem_nhds 0 hp)).exists
      have hh := valid_cons.mp (hv t)
      have hg := gap hh.1 (center_inside hh.2)
      have hu := norm_sub_le (d t:ℂ) (ratio (w t))
      rw [norm_intCast,hb] at hu
      have hz := mem_ball_zero_iff.mp (center_inside hh.2)
      dsimp only at h
      rw [dist_zero_right,offset,ratio,Rat.cast_inv,Rat.cast_sub,Rat.cast_intCast,norm_inv,
        inv_lt_inv₀ (zero_lt_one.trans hg) (by positivity)] at h
      rw [hb] at h
      linarith
    exact he

end LeanLibrary.FixedDepth
