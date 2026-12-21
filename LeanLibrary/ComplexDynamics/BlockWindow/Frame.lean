module

public import LeanLibrary.ComplexDynamics.BlockWindow.Normal

/-! BlockWindow — Frame. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockWindow

open LeanLibrary.TraceBarrier LeanLibrary.BoundedTransfer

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


variable {W : List ℤ}

structure Frame (L : List ℤ) (m : ℤ) (b : ℂ) : Prop where
  valid : Valid L
  small : ‖b‖ ≤ 1
  real : b.im = 0
  value : ∀ z, 1 < ‖(m:ℂ)-z‖ →
    window L m z = offset L + ((m:ℂ)-b-z)⁻¹ / (size L:ℂ)^2

theorem frame (hw : Valid L) (m : ℤ) : ∃ b, Frame L m b := by
  obtain ⟨b,hs,hr,h⟩ := formula hw m
  exact ⟨b,hw,hs,hr,h⟩

theorem Frame.nonzero (h : Frame L m b) (hz : 1 < ‖(m:ℂ)-z‖) : (m:ℂ)-b-z ≠ 0 := by
  rw [sub_right_comm,sub_ne_zero]
  exact fun he => (not_lt.mpr h.small) (he ▸ hz)

theorem Frame.diff (h : Frame L m b) (hz : 1 < ‖(m:ℂ)-z‖) :
    HasDerivAt (window L m) ((((m:ℂ)-b-z)*(size L:ℂ))^2)⁻¹ z := by
  have hd := (((hasDerivAt_id' z).const_sub ((m:ℂ)-b)).inv (h.nonzero hz)
    |>.div_const ((size L:ℂ)^2)).const_add (offset L)
  rw [neg_neg,← div_mul_eq_div_div,one_div,← mul_pow] at hd
  apply hd.congr_of_eventuallyEq
  have ho : ∀ᶠ u in 𝓝 z, 1 < ‖(m:ℂ)-u‖ :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).mem_nhds hz
  filter_upwards [ho] with u hu using h.value u hu

theorem Frame.order_sq (h : Frame L m b) (hm : 2 ≤ |(m:ℝ)|) (hw : Valid W) :
    (size (L ++ m::W):ℝ)^2 =
      ‖(m:ℂ)-b-offset W‖^2 * (size L:ℝ)^2 * (size W:ℝ)^2 := by
  have ha : Valid (L ++ m::W) := by
    intro k hk
    exact (List.mem_append.mp hk).elim (h.valid k) ((valid_cons.mpr ⟨hm,hw⟩) k)
  have he := BlockFraction.derivative ha
  have hg : 1 < ‖(m:ℂ)-fractions W 0‖ := by
    rw [BlockFraction.center]
    exact gap hm (center_inside hw)
  have hd := (h.diff hg).comp 0 (BlockFraction.derivative hw)
  change HasDerivAt (fractions (L ++ m::W)) ((size (L ++ m::W):ℂ)^2)⁻¹ 0 at he
  rw [join,fractions] at he
  have heq := he.unique hd
  rw [← mul_inv,inv_inj,BlockFraction.center] at heq
  have hn := congrArg norm heq
  simpa only [norm_mul,norm_pow,norm_natCast,mul_pow,offset,size] using hn

end LeanLibrary.BlockWindow
