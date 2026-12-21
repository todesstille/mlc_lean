module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Location

/-! ReturnAltitude — Prefixes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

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


variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

theorem after_prefix (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (b₀ : Setup C l μ r K) (d : Charted (chainPeriod ang n) n (mH n) r P)
    (hi : Inward r P) (he : ∀ i, n = i+1 → param (P 0) = roots i)
    (ht : (ang n:ℂ) ∈ ball 0 (targetR r))
    (hl : LargeList K L) (hne : offset L ≠ (ang n:ℂ))
    (hz : z ∈ ball (0:ℂ) (targetR r))
    (hm : param (P (fractions L z)) ∈ side E n) :
    0 ≤ z⁻¹.im ∧ z⁻¹.im ≤ lossR r := by
  have hr := b₀.regime.1
  cases L with
  | nil => exact reciprocal h E hr.pos d hi he hz hm
  | cons m L =>
    obtain ⟨F,Ω,hf⟩ := d.append b₀ hl
    have hu := target_pos hr.pos
    have hw := (E n).data.wake
    have ha := (E n).data.root
    have hc := (HyperbolicBoundary.frontier_subset ha.1 ha.2.1).2
    obtain ⟨hv,hx⟩ := small_first b₀.large hu b₀.fits hl
    have h₀ : param ((P ∘ fractions (m::L)) 0) ∉ side E n := by
      rw [comp_apply,BlockFraction.center]
      exact location h E d hr ht ⟨hx,by simp⟩ hne
    have ht' : ball (0:ℂ) (targetR r) ⊆ ball 0 r := by
      apply ball_subset_ball
      unfold targetR scaleR
      linarith [hr.pos]
    refine ⟨?_,strip hw hc hr.pos (hf.analytic.mono ht')
      (fun _ => inward hf) h₀ hz hm⟩
    rw [inv_im]
    apply div_nonneg _ (normSq_nonneg _)
    apply neg_nonneg.mpr
    by_contra! hh
    have hx' := range_one hr hz
    have hy := fraction_range b₀.large hu b₀.fits hl hx'
    have hpos := fraction_upper hv hx' hh
    exact location h E d hr ht ⟨hy,hpos.le⟩
      (fun h => hpos.ne (by rw [h];simp)) hm

theorem different (hl : Valid L) {W : List ℤ} (hw : Valid W)
    (hm : 2 ≤ |(m:ℝ)|) : offset L ≠ offset (L ++ m::W) := by
  obtain ⟨b,hb⟩ := frame hl m
  have hz : 1 < ‖(m:ℂ)-offset W‖ := gap hm (center_inside hw)
  rw [← at_tail,hb.value _ hz]
  exact fun h => (div_ne_zero (inv_ne_zero (hb.nonzero hz)) (pow_ne_zero _ (size_ne L)))
    (add_left_cancel (by rw [add_zero];exact h.symm))

theorem window_band (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (b₀ : Setup C l μ r K) (d : Charted (chainPeriod ang n) n (mH n) r P)
    (hi : Inward r P) (he : ∀ i, n = i+1 → param (P 0) = roots i)
    (ht : (ang n:ℂ) ∈ ball 0 (targetR r))
    (hl : LargeList K L) {W : List ℤ} (hw : Valid W) (hm : 2 ≤ |(m:ℝ)|)
    (ht' : ang n = ratio (L ++ m::W)) (hz : fraction m z ∈ ball (0:ℂ) (targetR r))
    (ha : param (P (window L m z)) ∈ side E n) :
    -(lossR r) ≤ z.im ∧ z.im ≤ 0 := by
  have hv : Valid L := fun a hh => b₀.large.trans (hl a hh).le
  have hn : offset L ≠ (ang n:ℂ) := by rw [ht'];exact different hv hw hm
  obtain ⟨h₁,h₂⟩ := after_prefix h E b₀ d hi he ht hl hn hz ha
  simp only [fraction,inv_inv,sub_im,intCast_im,zero_sub] at h₁ h₂
  constructor <;> linarith

end LeanLibrary.ReturnAltitude
