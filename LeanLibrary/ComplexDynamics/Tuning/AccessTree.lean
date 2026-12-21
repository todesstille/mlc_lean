module

public import LeanLibrary.ComplexDynamics.Tuning.AccessBranches

/-! Every finite tree of inverse angles is carried bijectively to the target tree. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
open LeanLibrary.EdgeFibers LeanLibrary.FourRayTips LeanLibrary.FourRayReturn
open LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnLocus
open LeanLibrary.RoomSeparation LeanLibrary.NeutralChords
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

namespace AccessMap

variable {A : ℂ → ℂ}

theorem branch_inj (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (he : A u = A v) (hp : squareIter ((m+1)*k) u = squareIter ((m+1)*k) v) :
    u = v := by
  induction k with
  | zero => simpa [squareIter] using hp
  | succ k ih =>
    rw [Nat.mul_succ,square_comp _ _ u,square_comp _ _ v] at hp
    exact ih (h.one_step_inj hw (cantor_forward hu _) (cantor_forward hv _) hp
      (by rw [h.iterate hu,h.iterate hv,he]))

theorem branch_lift (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : squareIter k v = A u) :
    ∃ a ∈ angularCantor α β m, squareIter ((m+1)*k) a = u ∧ A a = v := by
  induction k generalizing u with
  | zero => exact ⟨u,hu,by simp [squareIter],by simpa [squareIter] using hv.symm⟩
  | succ k ih =>
    rw [square_comp] at hv
    obtain ⟨b,hb,hb',hb''⟩ := h.one_step_lift hw hu
      (v := squareIter k v) (by simpa only [squareIter,pow_one] using hv)
    obtain ⟨a,ha,ha',ha''⟩ := ih hb hb''.symm
    exact ⟨a,ha,by rw [Nat.mul_succ,square_comp,ha',hb'],ha''⟩

theorem tree_bijection (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (k : ℕ) :
    BijOn A (angularFiber α β m ((m+1)*k) u) {v | squareIter k v = A u} := by
  refine ⟨?_,?_,?_⟩
  · rintro a ⟨ha,he⟩
    exact (h.iterate ha k).symm.trans (congrArg A he)
  · rintro a ⟨ha,hea⟩ b ⟨hb,heb⟩ he
    exact h.branch_inj hw ha hb he (hea.trans heb.symm)
  · intro v hv
    obtain ⟨a,ha,ha',ha''⟩ := h.branch_lift (k := k) hw hu (v := v) hv
    exact ⟨a,⟨ha,ha'⟩,ha''⟩

theorem endpoint (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ ({direction α,direction β} : Set ℂ)) : A u = 1 := by
  have ha : u ∈ angularCantor α β m := (edges_return (N := 1) hw hu).2
  have hn := norm_ne_zero_iff.mp ((h.unit ha).trans_ne one_ne_zero)
  have he := h.step _ ha
  rw [(endpoint_fixed hw hu).eq,sq] at he
  exact mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)

theorem periodic (h : AccessMap α β m c d H A) (hu : u ∈ returnAngles α β m k) :
    LeanLibrary.RayExceptions.periodicDirection k (A u) :=
  ⟨h.unit hu.2,(h.iterate hu.2 k).symm.trans (congrArg A hu.1.2)⟩

end AccessMap

end LeanLibrary.Tuning
