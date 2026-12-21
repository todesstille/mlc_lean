module

public import LeanLibrary.ComplexDynamics.FlightClock.Motion

/-! FlightClock — Labels. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightClock

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.TurnQuotient LeanLibrary.FiniteRayCuts LeanLibrary.ParabolicRoots
open LeanLibrary.PeriodicParameterPair
variable {F : ℕ → ℝ → ℂ → ℂ}

def band (n N : ℕ) (D : ℝ) (e : ℂ) (F : ℕ → ℝ → ℂ → ℂ) (h : ℝ) :=
  plane n '' (phaseOf '' family D e N (interval n h) F)

def anchor (n N : ℕ) (D : ℝ) (e : ℂ) (F : ℕ → ℝ → ℂ → ℂ) (h : ℝ) :=
  plane n (step D e F N h)

theorem mem_band (hk : N ≤ k) (ht : t ∈ interval n h) :
    plane n (step D e F k t) ∈ band n N D e F h :=
  mem_image_of_mem _ (mem_image_of_mem _ (mem_family.mpr ⟨k,hk,t,ht,rfl⟩))

theorem mem_anchor (hh : 0 < h) : anchor n N D e F h ∈ band n N D e F h :=
  mem_band le_rfl (left_mem_Icc.mpr (order n hh))

theorem labels (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (hn : 0 < n) (hp : Parabolic (n+1) (plane n (-1)))
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) :
    parameterAccess (plane n (-1)) =
      {paramPhase (anchor n N D 1 (problem n m M C δ Y G v 1) h),
       paramPhase (anchor n N D (-1) (problem n m M C δ Y G v (-1)) h)} := by
  have hm := g.ports.markings g.data g.fits
  have p₁ := passage (hm.route b (Or.inl rfl))
  have p₂ := passage (hm.route b (Or.inr rfl))
  obtain ⟨h₁,h₂,h₃,_⟩ := g.image b.small p₁
  obtain ⟨h₆,h₇,h₈,_⟩ := g.image b.small p₂
  refine (TerminalParameters.both hp (by omega) g.angle (Nat.succ_pos n)
    h₁ h₃ (mem_anchor g.ht) h₂ h₆ h₈ (mem_anchor g.ht) h₇ ?_).1
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨u',hu',he⟩
  have hg := hi (ball_subset_ball b.small.le (p₂.small hu'))
    (ball_subset_ball b.small.le (p₁.small hu)) he
  subst u'
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,hy'⟩ := hu'
  have heq : y = x := add_left_cancel hy'
  exact disjoint_left.mp (FlightSelection.separate (hm.chain b (Or.inl rfl))
    (hm.chain b (Or.inr rfl))) hx (heq ▸ hy)

theorem anchor_bounds (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) :
    h / 2^((2*N+1+M)*(n+1)) ≤ height n D e F N h ∧ height n D e F N h < 2*h := by
  have ht : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨hu,hc⟩ := motion g b he hf le_rfl ht
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact (g.lifted hu ht hc).2
  have hj := quadratic_height (plane n (step D e F N h)) 0 1
  simp [quadraticMap] at hj
  rw [height,parameterHeight,hj]
  exact mul_lt_mul_of_pos_left (g.free _ hu) (by norm_num)

theorem read (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hk : N ≤ k) (ht : t ∈ interval n h) :
    parameterRay (paramPhase (anchor n N D e F h)) (height n D e F k t) =
      plane n (step D e F k t) := by
  subst F
  have hm := g.ports.markings g.data g.fits
  obtain ⟨hs,_,hc,_⟩ := g.image b.small (passage (hm.route b he))
  have hz : plane n (step D e (problem n m M C δ Y G v e) k t) ∈
      band n N D e (problem n m M C δ Y G v e) h := mem_band hk ht
  unfold problem
  rw [← phase_constant hs g.angle.1 hc (mem_anchor g.ht) hz]
  exact (phase_inverse (hc _ hz).escape).2.2

end LeanLibrary.FlightClock
