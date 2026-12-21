module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Result

/-! The branch meeting the upper half-plane after removing one logarithmic lift. -/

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

def core (x : ℂ) := connectedComponentIn (punctured x) I

def sky := {z : ℂ | 0 < z.im}

theorem sky_inside (hx : param x ∈ outside) : sky ⊆ punctured x := by
  intro z hz
  change 0 < z.im at hz
  have h : param z ∈ mainCardioid := by
    rw [cardioid_image];exact ⟨turn z,turn_inside hz,rfl⟩
  change param z ∈ mandelbrotSet ∧ z ≠ x
  exact ⟨mainCardioid_subset_mandelbrotSet h,fun he => hx.1.2 (he ▸ h)⟩

theorem sky_core (hx : param x ∈ outside) : sky ⊆ core x :=
  (convex_halfSpace_gt imLm.isLinear (0:ℝ)).isPreconnected.subset_connectedComponentIn
    (show I ∈ sky by simp [sky]) (sky_inside hx)

theorem core_unbounded (hx : param x ∈ outside) : ¬ Bornology.IsBounded (core x) := by
  intro hb
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp hb
  let z := ((|r|+1:ℝ):ℂ) * I
  have hi : z.im = |r|+1 := by simp [z]
  have hs : z ∈ sky := by change 0 < z.im;rw [hi];positivity
  have he := (im_le_norm z).trans (mem_closedBall_zero_iff.mp (hr (sky_core hx hs)))
  linarith [le_abs_self r]

theorem join_core (h : IsPreconnected V) (hs : V ⊆ punctured x)
    (hy : y ∈ V) (hc : y ∈ core x) : V ⊆ core x := by
  unfold core
  rw [connectedComponentIn_eq hc]
  exact h.subset_connectedComponentIn hy hs

theorem close_core (hx : y ∈ punctured x) (h : y ∈ closure (core x)) : y ∈ core x := by
  have hp := (show IsPreconnected (core x) from isPreconnected_connectedComponentIn).subset_closure
    (subset_insert y _) (insert_subset h subset_closure)
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp (show (closure (core x)).Nonempty from ⟨_,h⟩)
  exact join_core hp (insert_subset hx (connectedComponentIn_subset _ _))
    (mem_insert_of_mem y hz) hz (mem_insert _ _)

theorem above (hx : param x ∈ outside) (hy : 0 ≤ y.im) (hn : y ≠ x) : y ∈ core x := by
  have hm : param y ∈ closure mainCardioid := by
    rw [← closed_cardioid_image];exact ⟨turn y,closed_upper hy,rfl⟩
  have hi : param y ∈ mandelbrotSet := closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet hm
  have hu : y ∈ punctured x := by change param y ∈ mandelbrotSet ∧ y ≠ x;exact ⟨hi,hn⟩
  apply close_core hu
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨y+((ε/2:ℝ):ℂ)*I,sky_core hx (by simp [sky];linarith),?_⟩
  rw [dist_comm,dist_eq_norm]
  simp [abs_of_pos hε]
  linarith

end LeanLibrary.LimbSheets
