module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Strip

/-! ProjectedBand — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProjectedBand

open Complex Function Set Filter Metric Topology

open LeanLibrary.ExternalBand LeanLibrary.PhysicalFlightMarks LeanLibrary.RootPetal
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledIteration LeanLibrary.HolomorphicCollar LeanLibrary.LiftedHorn

variable {c u v w z x : ℂ} {n l m q M : ℕ} {Y G : ℂ → ℂ → ℂ}
variable {C δ K h R D ρ t : ℝ} {S A : Set ℂ}

/-- Both the gate and the remaining room are stable under joint
perturbations of the parameter and physical point. -/
theorem ready_near (d : Data n l C δ Y G) (hz : ready n l m C δ Y u z) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (u,z), ready n l m C δ Y p.1 p.2 := by
  have hc := (d.clock_analytic hz).continuousAt
  obtain ⟨w,hw,hb,he⟩ := hz
  have ha := open_range d.sheet (p := u) (y := RootPetal.advance n m u z) ⟨w,hw,he⟩
  have hd : ContinuousAt (fun p : ℂ × ℂ => (p.1,RootPetal.advance n m p.1 p.2)) (u,z) :=
    continuousAt_fst.prodMk_nhds (d.advance_analytic hw.1 _ _).continuousAt
  have hh : ∀ᶠ p : ℂ × ℂ in 𝓝 (u,z), (RootPetal.clock n m C δ Y p.1 p.2).re+m+l < n-C := by
    refine ((continuous_re.continuousAt.comp hc).add continuousAt_const
      |>.add continuousAt_const).eventually_lt continuousAt_const ?_
    change (RootPetal.clock n m C δ Y u z).re+m+l < n-C
    rw [d.value hw he,sub_re,natCast_re,sub_add_cancel]
    exact hb
  filter_upwards [hd.tendsto.eventually ha,hh] with p hp h
  obtain ⟨y,hy,hz⟩ := hp
  refine ⟨y,hy,?_,hz⟩
  rw [d.value (u := p.1) (w := y) (m := m) (z := p.2) hy hz,sub_re,natCast_re,
    sub_add_cancel] at h
  exact h

def raw (n : ℕ) (v u z : ℂ) := stripRay v (plane n u) z

theorem raw_near (d : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
    (hz : potential (plane n u) 0 < z.re) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (u,z),
      p.1 ∈ ball (-1:ℂ) δ ∧ potential (plane n p.1) 0 < p.2.re := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => potential (plane n p.1) 0) (u,z) :=
    continuous_green_pair.continuousAt.comp
      (f := fun p : ℂ × ℂ => (plane n p.1,0))
      (((d.parameter hu).continuousAt.comp (x := (u,z)) (f := @Prod.fst ℂ ℂ) continuousAt_fst).prodMk_nhds (continuousAt_const (y := (0:ℂ))))
  exact (continuousAt_fst.eventually (isOpen_ball.eventually_mem hu)).and
    (hc.eventually_lt (continuous_re.continuousAt.comp continuousAt_snd) hz)

theorem raw_regular (d : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
    (hv : ‖v‖ = 1) (hz : potential (plane n u) 0 < z.re) :
    ContinuousAt (uncurry (raw n v)) (u,z) ∧ AnalyticAt ℂ (raw n v u) z ∧
      AnalyticAt ℂ (fun a => raw n v a z) u := by
  obtain ⟨hc,ha,hb⟩ := ray_regular hv hz
  exact ⟨hc.comp (x := (u,z)) (f := fun p : ℂ × ℂ => (plane n p.1,p.2))
    (((d.parameter hu).continuousAt.comp (x := (u,z)) (f := @Prod.fst ℂ ℂ) continuousAt_fst).prodMk_nhds continuousAt_snd),
    ha,hb.comp (d.parameter hu)⟩

end LeanLibrary.ProjectedBand
