module

public import LeanLibrary.ComplexDynamics.LimbSheets.Opposite

/-! LimbSheets — Cardioid. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbSheets

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning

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

theorem opposite_part (hx : param x ∈ outside) (y : ℂ) :
    opposite y '' disk ⊆ core x := by
  have hi (z) (hz : z ∈ disk) : z ∈ closedDisk := ball_subset_closedBall hz
  have hp : opposite y '' disk ⊆ punctured x := by
    rintro _ ⟨z,hz,rfl⟩
    have hh : param (opposite y z) ∈ mainCardioid := by
      rw [opposite_param _ (hi _ hz),cardioid_image]
      exact ⟨z,hz,rfl⟩
    change param (opposite y z) ∈ mandelbrotSet ∧ opposite y z ≠ x
    exact ⟨mainCardioid_subset_mandelbrotSet hh,fun h => hx.1.2 (h ▸ hh)⟩
  have hc : IsPreconnected (opposite y '' disk) :=
    (isConnected_ball (x := (0:ℂ)) one_pos).2.image _
      (fun z hz => (opposite_continuous _ (hi z hz)).continuousWithinAt)
  have ht : (1:ℂ) ∈ closedDisk := by simp [closedDisk]
  have hb : (1:ℂ) ∈ closure disk := by rwa [disk,closure_ball _ one_ne_zero]
  have hn : opposite y 1 ≠ x := by
    intro he
    apply hx.2
    rw [← he,opposite_param _ ht,at_cusp];rfl
  have hu : opposite y 1 ∈ core x :=
    above hx (upper_of_small (by rw [opposite_turn _ ht,show (2:ℂ)-1=1 by norm_num];exact ht)) hn
  have he := mem_closure_image (opposite_continuous y ht) hb
  have hm := hc.subset_closure (subset_insert _ _) (insert_subset he subset_closure)
  exact (subset_insert _ _).trans (join_core hm
    (insert_subset (connectedComponentIn_subset _ _ hu) hp) (mem_insert _ _) hu)

/-- Every logarithmic lift of the closed cardioid, except the deleted point,
stays attached to the unbounded component. -/
theorem cardioid_core (hx : param x ∈ outside) (hy : param y ∈ closure mainCardioid)
    (hn : y ≠ x) : y ∈ core x := by
  have hm := closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet hy
  rw [← closed_cardioid_image] at hy
  obtain ⟨w,hw,he⟩ := hy
  rcases choice he with ht|ht
  · exact above hx (upper_of_small (ht.symm ▸ hw)) hn
  have hu : y ∈ punctured x := by change param y ∈ mandelbrotSet ∧ y ≠ x;exact ⟨hm,hn⟩
  apply close_core hu
  have hb : w ∈ closure disk := by rwa [disk,closure_ball _ one_ne_zero]
  have hh := closure_mono (opposite_part hx y)
    (mem_closure_image (opposite_continuous y hw) hb)
  simpa only [opposite,ht,sub_self,zero_div,add_zero] using hh

end LeanLibrary.LimbSheets
