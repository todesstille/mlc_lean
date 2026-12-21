module

public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! Solving the external parameter equation with moving dynamical targets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingPhase

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.StripCuts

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


open scoped NNReal
variable {X Y : Set ℂ} {d : ℂ → ℂ}

/-- Small holomorphic self-map on the moving phase disk. The parameter
set can be a curve, and the centre need only vary continuously on it. -/
structure Small (f : ℂ → ℂ) (a : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ f (closedBall a (2*r))
  close : ∀ z ∈ closedBall a (2*r), dist (f z) a ≤ r/2

theorem Small.differentiable (h : Small f a r) (hz : z ∈ closedBall a r) :
    DifferentiableAt ℂ f z :=
  (h.analytic z (closedBall_subset_closedBall (by linarith [h.pos]) hz)).differentiableAt

theorem Small.deriv_le (h : Small f a r) (hz : z ∈ closedBall a r) :
    ‖deriv f z‖ ≤ 1/2 := by
  let g := fun x => f x-a
  have hs : closedBall z r ⊆ closedBall a (2*r) := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [dist_triangle w z a,mem_closedBall.mp hw,mem_closedBall.mp hz])
  have hd : DifferentiableOn ℂ g (closedBall a (2*r)) :=
    h.analytic.differentiableOn.sub_const _
  have hu := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h.pos
    (hd.diffContOnCl_ball hs) (C := r/2) (fun w hw => by
      rw [show g w = f w-a from rfl,← dist_eq_norm];exact h.close w (hs (sphere_subset_closedBall hw)))
  have he : deriv g z = deriv f z :=
    ((h.differentiable hz).hasDerivAt.sub_const a).deriv
  rw [he,div_right_comm,div_self h.pos.ne'] at hu
  exact hu

theorem Small.lipschitz (h : Small f a r) (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) :
    dist (f x) (f y) ≤ (1/2:ℝ)*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => h.differentiable hz) (fun _ hz => h.deriv_le hz) hy hx

theorem Small.maps (h : Small f a r) : MapsTo f (closedBall a r) (closedBall a r) := by
  intro z hz
  have hh := h.close z (closedBall_subset_closedBall (by linarith [h.pos]) hz)
  exact mem_closedBall.mpr (hh.trans (half_le_self h.pos.le))

theorem Small.fixed (h : Small f a r) : ∃! z, z ∈ closedBall a r ∧ f z = z := by
  have hc : ContractingWith (1/2 : ℝ≥0) (MapsTo.restrict f _ _ h.maps) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x.val) (f y.val) ≤ _ * dist x.val y.val
    simpa using h.lipschitz x.property y.property
  obtain ⟨u,hu,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    h.maps hc (mem_closedBall_self h.pos.le) (edist_ne_top _ _)
  refine ⟨u,⟨hu,he⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  have hh := h.lipschitz hv hu
  rw [hv',show f u = u from he] at hh
  exact dist_le_zero.mp (by linarith)

end LeanLibrary.MovingPhase
