module

public import LeanLibrary.ComplexDynamics.ArmExterior.Result

/-! Paired landing points at the two different fixed points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompanionTip

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

/-- The selected inverse of the critical value in a square-root
coordinate. We keep analyticity in the interior to solve moving targets. -/
structure Sheet (N : ℕ) (B : ℝ) (K : Set ℂ) (P : ℂ → ℂ) : Prop where
  regular : AnalyticOnNhd ℂ P (interior K)
  continuous : ContinuousOn P K
  injective : InjOn P K
  small : ∀ w ∈ K, ‖P w‖ ≤ B
  hits : ∀ w ∈ K, picture N (P w) = w^2
  selects : ∀ t : ℂ, ‖t+1‖ ≤ 1/Real.pi → picture N t = -8/27 → t = P (axis centerMark)

/-- Use the full analytic transfer before the conjugate branch is
identified. This only requires the upper center to be present. -/
theorem sheets (hk : IsCompact K) (hi : K ⊆ X) (hu : axis centerMark ∈ K) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P, Sheet N B K P := by
  obtain ⟨S,hs,hk',hi'⟩ := exists_compact_between hk open_X hi
  obtain ⟨n,h,hpos,hb⟩ := ((transfers hs hi').and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(1/Real.pi+1)))))).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hy := target_ready ((n:ℝ)/8) hk isOpen_interior (Y := unrotate)
    (fun _ _ => unrotate_analytic _) (fun w hw => by simpa [unrotate,turn_jet.2.1] using hk' hw)
  refine ⟨(n:ℝ)/8,by positivity,?_⟩
  filter_upwards [hy,eventually_ge_atTop (n+m),match_seed n] with N hN hN' hw
  obtain ⟨g,hg⟩ := hm (N-n) (by omega)
  have he : N = n+(N-n) := by omega
  have hh : PhaseTargets.Chart (CuspMirror.advance g n) (interior S) ((n:ℝ)/8) N := by
    exact he.symm ▸ advance_chart hg hpos
  obtain ⟨Q,hq⟩ := hh.realize hN.1
  refine ⟨Q,hq.analytic (hN.2.mono (prod_mono_right (closedBall_subset_closedBall
    (by linarith [Nat.cast_nonneg (α := ℝ) n])))),hq.continuous,hq.injective ?_,hq.small,?_,?_⟩
  · intro t _ x _ y _ hxy
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hxy
  · intro w hw
    rw [picture,hq.orbit_eq _ hw,PhaseTargets.target,unrotate,mul_pow,← mul_assoc,squared_turn,one_mul]
  intro t ht hx
  have hr : ‖t‖ ≤ (n:ℝ)/2 := by
    have hu := norm_sub_norm_le t (-1)
    rw [norm_neg,norm_one,sub_neg_eq_add] at hu
    linarith
  exact determined he hg hN.1 hq hu hr (hw t ht hx)

theorem Sheet.slope (h : Sheet N B K P) (hr : 0 < r)
    (hs : closedBall u (2*r) ⊆ interior K)
    (hx : x ∈ closedBall u r) (hy : y ∈ closedBall u r) :
    dist (P x) (P y) ≤ B/r*dist x y := by
  have hd : AnalyticOnNhd ℂ P (closedBall u (2*r)) := h.regular.mono hs
  have hl := closedBall_subset_closedBall (x := u) (show r ≤ 2*r by linarith)
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall u r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z (hl hz)).differentiableAt) _ hy hx
  intro z hz
  have hh : closedBall z r ⊆ closedBall u (2*r) := fun w hw =>
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hw,mem_closedBall.mp hz,dist_triangle w z u])
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.differentiableOn.diffContOnCl_ball hh)
    (fun w hw => h.small w (interior_subset (hs (hh (sphere_subset_closedBall hw)))))

end LeanLibrary.CompanionTip
