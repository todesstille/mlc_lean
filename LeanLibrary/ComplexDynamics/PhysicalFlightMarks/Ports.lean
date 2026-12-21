module

public import LeanLibrary.ComplexDynamics.PhysicalFlightMarks.Frame

/-! PhysicalFlightMarks — Ports. -/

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

variable {R : ℝ}

theorem Frame.ports (g : Frame n l m M C δ Y G v h ρ K D R) :
    Ports K D ρ (interval n h) h (2^(n+1)*h) G
      (input n m M C δ Y) (output n m C δ Y v) := by
  refine ⟨g.pos,isPreconnected_Icc,left_mem_Icc.mpr (order n g.ht),
    right_mem_Icc.mpr (order n g.ht),?_,?_,?_,fun u hu => (g.x _ hu).2.2,
    fun u hu t ht => (g.y _ hu _ ht).2.2.2,fun _ hu => g.ends hu⟩
  · intro u hu
    have hi : AnalyticAt ℂ (initial n M) u :=
      (g.data.advance_analytic (ball_subset_ball g.fits hu) 0 (M*(n+1))).comp
        (f := fun z => (z,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
    exact (g.data.mark_analytic (g.x _ hu).1).comp (f := fun z => (z,initial n M z))
      (analyticAt_id.prod hi)
  · intro t ht u hu
    have hf := (g.free u hu).trans_le ht.1
    have ha := (RightAccess.analytic_ray g.angle.1 hf).comp
      (g.data.parameter (ball_subset_ball g.fits hu))
    exact (g.data.mark_analytic (g.y u hu t ht).1).comp (f := fun z => (z,goal n v z t))
      (analyticAt_id.prod ha)
  intro u hu t ht
  have ht' : ContinuousWithinAt (goal n v u) (interval n h) t :=
    (upper_tail_continuous g.angle.1 (g.free u hu)).mono Icc_subset_Ici_self t ht
  exact (g.data.mark_analytic (g.y _ hu _ ht).1).continuousAt.comp_continuousWithinAt
    (f := fun s => (u,goal n v u s)) (continuousWithinAt_const.prodMk_nhds ht')

theorem Frame.lifted (g : Frame n l m M C δ Y G v h ρ K D R)
    (hu : u ∈ ball (-1:ℂ) ρ) (ht : t ∈ interval n h)
    (hc : crosses G u (input n m M C δ Y u) (output n m C δ Y v u t) k) :
    captured v (plane n u) ∧ t ≤ 2^((2*k+1+M)*(n+1)) * parameterHeight (plane n u) := by
  have ha := g.x _ hu
  have hb := g.y _ hu _ ht
  have hh := abs_le.mp ((abs_re_le_norm _).trans ha.2.1)
  have he := (re_le_norm _).trans hb.2.1
  obtain ⟨hl,hr⟩ := arrive g.data (ball_subset_ball g.fits hu)
    (by linarith [g.room,g.positive,g.norm]) g.positive ha.1 hb.1 hc
    (by linarith [g.room,g.positive])
  have hg := upper_height g.angle.1 ((g.free _ hu).trans_le ht.1)
  have hm : RayDescent.marked (plane n u) v (goal n v u t) := by
    unfold RayDescent.marked goal
    rw [hg]
    exact ⟨(g.free _ hu).trans_le ht.1,rfl⟩
  refine ⟨capture hm hl,?_⟩
  rw [← hg]
  exact critical_budget hr

end LeanLibrary.PhysicalFlightMarks
