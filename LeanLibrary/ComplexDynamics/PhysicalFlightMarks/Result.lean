module

public import LeanLibrary.ComplexDynamics.PhysicalFlightMarks.Ports

/-! PhysicalFlightMarks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalFlightMarks

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

open LeanLibrary.FullTurnLift

open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {b h : ℝ} {M N : ℕ}

open LeanLibrary.PeriodicParameterPair LeanLibrary.ParabolicRoots
variable {R B : ℝ} {S : Set ℂ}

theorem Frame.image (g : Frame n l m M C δ Y G v h ρ K D R) (hs : (N:ℝ)⁻¹ < ρ)
    (p₀ : Passage N (interval n h) G (input n m M C δ Y) (output n m C δ Y v) S) :
    IsPreconnected (plane n '' S) ∧ plane n (-1) ∈ closure (plane n '' S) ∧
    (∀ c ∈ plane n '' S, captured v c) ∧
    ∃ c ∈ plane n '' S, h / 2^((2*N+1+M)*(n+1)) ≤ parameterHeight c := by
  have hh : S ⊆ ball (-1:ℂ) ρ := p₀.small.trans (ball_subset_ball hs.le)
  have hc : ContinuousOn (plane n) S := fun u hu =>
    (g.data.parameter (ball_subset_ball g.fits (hh hu))).continuousAt.continuousWithinAt
  have ht := (g.data.parameter (mem_ball_self (g.pos.trans_le g.fits))).continuousAt
  refine ⟨p₀.joins.image _ hc, ht.continuousWithinAt.mem_closure_image p₀.tip,?_,?_⟩
  · rintro c ⟨u,hu,rfl⟩
    obtain ⟨k,_,t,h₁,h₂⟩ := p₀.targets _ hu
    exact (g.lifted (hh hu) h₁ h₂).1
  have hl : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨u,hu,he⟩ := p₀.initial _ hl
  refine ⟨_,⟨u,hu,rfl⟩,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (g.lifted (hh hu) hl he).2

/-- Entire periodic tails from a single physical fundamental segment,
with no prescribed angular correspondence for the two sectors. -/
theorem Frame.tails (g : Frame n l m M C δ Y G v h ρ K D R)
    (b₀ : Start B K D ρ N) (hn : 0 < n) (hp : Parabolic (n+1) (plane n (-1)))
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) :
    ∀ w ∈ parameterAccess (plane n (-1)),
      ∀ t ∈ Ioc 0 (h / 2^((2*N+1+M)*(n+1))),
        parameterRay w t ∈ plane n '' ball (-1:ℂ) (N:ℝ)⁻¹ := by
  obtain ⟨S,T,hd,p₁,p₂⟩ := passages g.ports g.data g.fits b₀
  obtain ⟨h₁,h₂,h₃,c,h₄,h₅⟩ := g.image b₀.small p₁
  obtain ⟨h₆,h₇,h₈,d,h₉,h₁₀⟩ := g.image b₀.small p₂
  have hh : Disjoint (plane n '' S) (plane n '' T) := by
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨u',hu',he⟩
    have hg := hi (ball_subset_ball b₀.small.le (p₂.small hu'))
      (ball_subset_ball b₀.small.le (p₁.small hu)) he
    exact disjoint_left.mp hd hu (hg ▸ hu')
  have hg := (TerminalParameters.both hp (by omega) g.angle (Nat.succ_pos n)
    h₁ h₃ h₄ h₂ h₆ h₈ h₉ h₇ hh).2
  intro w hw t ht
  have hj := hg _ hw t ⟨ht.1,ht.2.trans (le_min h₅ h₁₀)⟩
  exact union_subset (image_mono p₁.small) (image_mono p₂.small) hj

end LeanLibrary.PhysicalFlightMarks
