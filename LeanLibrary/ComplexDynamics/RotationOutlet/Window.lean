module

public import LeanLibrary.ComplexDynamics.RotationOutlet.Cone

/-! RotationOutlet — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationOutlet

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

open LeanLibrary.OutgoingStripDisk
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SignedOrbit
open LeanLibrary.FamilyReturn LeanLibrary.CoherentPanel LeanLibrary.ExteriorCylinder
open LeanLibrary.SignedFatouSheet LeanLibrary.LiftSeam LeanLibrary.SheetVertex
open scoped ComplexConjugate
variable {d : Profile} {μ δ : ℝ} {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.MovingFlight LeanLibrary.PetalExtension LeanLibrary.PetalSaturation
variable {F : ℂ → ℂ → ℂ} {A X : ℂ → ℂ} {Ω : ℂ → Set ℂ} {S : Set ℂ} {p : ℂ}

open LeanLibrary.SignedOutgoing
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.LiftedFamily
open LeanLibrary.RotationInverse LeanLibrary.SignedOutgoing
variable {r K T : ℝ} {k : ℤ} {α : ℂ → ℂ}

/-- The window radius increases with j. -/
def patch (k : ℤ) (j : ℕ) :=
  {z : ℂ | z ≠ 0 ∧ ‖(k:ℂ)-z⁻¹‖ < (j:ℝ)/8}

theorem patch_open (k : ℤ) (j : ℕ) : IsOpen (patch k j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : ContinuousAt (fun z : ℂ => ‖(k:ℂ)-z⁻¹‖) z :=
    (continuousAt_const.sub (continuousAt_id.inv₀ hz.1)).norm
  filter_upwards [isOpen_ne.mem_nhds hz.1,hc.eventually (gt_mem_nhds hz.2)] with y hy hu
  exact ⟨hy,hu⟩

structure Ready (C r : ℝ) (k : ℤ) (j : ℕ) : Prop where
  positive : 0 < (j:ℝ)
  large : 16*j ≤ k.natAbs
  inside : (j:ℝ)/8+1/targetR r < |(k:ℝ)|
  loss : 2*lossR r ≤ (j:ℝ)/8
  time : SignedOutgoing.Fits C j (k.natAbs-16*j)

theorem ready (C : ℝ) (r : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∃ M : ℝ, ∀ k : ℤ, M < |(k:ℝ)| → Ready C r k j := by
  filter_upwards [coverage C,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 0 (16*lossR r)))] with j hj h
  obtain ⟨hp,hl⟩ := max_lt_iff.mp h
  obtain ⟨m,hm⟩ := eventually_atTop.1 hj
  refine ⟨max ((j:ℝ)/8+1/targetR r) ((m:ℝ)+16*j),?_⟩
  intro k hk
  obtain ⟨hi,ht⟩ := max_lt_iff.mp hk
  rw [← abs_cast] at ht
  have hh : m + 16*j ≤ k.natAbs := by exact_mod_cast ht.le
  exact ⟨hp,by omega,hi,by linarith,hm _ (by omega)⟩

theorem Ready.member (h : Ready C r k j) (hr : 0 < r) (hz : z ∈ patch k j) :
    z ∈ ball (0:ℂ) (targetR r) := by
  have hp := norm_sub_norm_le (k:ℂ) z⁻¹
  rw [norm_intCast,norm_inv] at hp
  have hu : (targetR r)⁻¹ < ‖z‖⁻¹ := by rw [← one_div];linarith [h.inside,hz.2]
  rw [mem_ball_zero_iff]
  by_contra! hle
  exact hu.not_ge (by simpa only [one_div] using one_div_le_one_div_of_le (target_pos hr) hle)

theorem Ready.phase_bound (h : Ready C r k j) (e : Model F Ω r α) (hz : z ∈ patch k j) :
    chi F r z ∈ ball (0:ℂ) (r/2) ∧ sector (chi F r z) ∧
    ‖phase (k.natAbs-16*j) (chi F r z)+16*j‖ ≤ (j:ℝ)/4 := by
  obtain ⟨hi,hn,hu⟩ := last_angle e (h.member e.angles.pos hz) hz.1 hz.2.le
  have hl : 16*(j:ℝ) ≤ |(k:ℝ)| := by
    rw [← abs_cast]
    exact_mod_cast h.large
  have hv := cone hn hu (by linarith [h.loss,h.positive])
  exact ⟨hi,hv.1,(shift hv.2 h.large).trans (by linarith [h.loss])⟩

end LeanLibrary.RotationOutlet
