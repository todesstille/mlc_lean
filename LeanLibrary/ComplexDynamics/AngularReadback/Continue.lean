module

public import LeanLibrary.ComplexDynamics.AngularReadback.Open

/-! AngularReadback — Continue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularReadback

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

theorem connected_lift {f : ℂ → ℂ}
    (ho : IsOpen (f '' interior (disc D))) (hc : IsClosed (f '' disc D))
    (hS : IsPreconnected S) (hi : (S ∩ (f '' disc D)).Nonempty)
    (hd : 0 < D)
    (hf : ∀ s ∈ disc D, f s ∈ S → ‖s+2*D‖ ≤ D/1024) : S ⊆ f '' disc D := by
  have hh : ∀ x ∈ S, x ∈ f '' disc D → x ∈ f '' interior (disc D) := by
    rintro _ hx ⟨s,hs,rfl⟩
    refine ⟨s,?_,rfl⟩
    rw [disc,interior_closedBall _ (by positivity),mem_ball,dist_eq_norm,neg_mul,sub_neg_eq_add]
    linarith [hf s hs hx]
  have hu : S ⊆ f '' interior (disc D) ∪ (f '' disc D)ᶜ :=
    fun x hx => or_iff_not_imp_right.mpr fun h => hh x hx (not_not.mp h)
  obtain ⟨x,hx,hx'⟩ := hi
  intro y hy
  by_contra hn
  obtain ⟨z,_,hz,hz'⟩ := hS _ _ ho hc.isOpen_compl hu
    ⟨x,hx,hh x hx hx'⟩ ⟨y,hy,hn⟩
  exact hz' (image_mono interior_subset hz)

theorem iterate_rotation (i : ℕ) (u : ℂ) (α : ℝ) :
    squareIter i (u * direction α) = squareIter i u * direction (2^i*α) := by
  rw [← angleAfter,angle_power]
  simp [squareIter,mul_pow]

/-- At the marked parameter height the whole narrow sector is
contained in the phase disc. This uses the barrier on its boundary
and involves no derivative estimate on the parameter uniformization. -/
theorem follow (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hc : Clocked n m M C δ Y G D R e k i) (hw : Wide n l m C δ Y G h ρ K D τ)
    (hu : ‖u‖ = 1) (hp : squareIter i u = label id 1 n) (ht : 0 < t)
    (hf : 2^i*t ∈ interval n h)
    (ha : ∃ s ∈ disc D, parameterRay u t = plane n (phase e k s))
    (hα : |α| ≤ τ*t) : ∃ s ∈ disc D, parameterRay (u * direction α) t =
      plane n (phase e k s) := by
  let L := Icc (-(τ*t)) (τ*t)
  let P := fun a : ℝ => parameterRay (u * direction a) t
  have ht' := (abs_nonneg _).trans hα
  have h₀ : (0:ℝ) ∈ L := ⟨neg_nonpos.mpr ht',ht'⟩
  have hs : IsPreconnected (P '' L) :=
    isPreconnected_Icc.image _ (rotate_continuous hu ht).continuousOn
  obtain ⟨ho,hd⟩ := chart_domain g b he hk hi
  obtain ⟨s,hs',hs''⟩ := ha
  have hh : P 0 = (plane n ∘ phase e k) s := by simpa [P,direction] using hs''
  have hl := connected_lift ho hd hs
    ⟨_,mem_image_of_mem _ h₀,⟨s,hs',hh.symm⟩⟩ (by linarith [b.large])
  have hy : ∀ z ∈ disc D, (plane n ∘ phase e k) z ∈ P '' L → ‖z+2*D‖ ≤ D/1024 := by
    rintro z hz ⟨a,ha,heq⟩
    have hn : ‖u * direction a‖ = 1 := by rw [norm_mul,hu,direction_norm,one_mul]
    refine hc.tight g b he hk hz hn ht heq hf.1 ?_
    rw [iterate_rotation,hp]
    apply hw _ hf
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i),mul_left_comm τ]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ha) (by positivity)
  obtain ⟨z,hz,hz'⟩ := hl hy (mem_image_of_mem P (abs_le.mp hα))
  exact ⟨z,hz,hz'.symm⟩

end LeanLibrary.AngularReadback
