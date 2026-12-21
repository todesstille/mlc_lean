module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Physical

/-! ProjectedBand — Projection. -/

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
open LeanLibrary.PrimaryFlightWindow

/-- The physical short period and the single horn iterate agree
as germs at every overlap of the fundamental band. -/
theorem cylinder (g : Frame n l m M C δ Y G v h ρ K D R)
    (hS : Window n l m C δ Y G v h ρ K D R S) :
    Family (horn G) (factor n) (ball (-1:ℂ) ρ) S (chart n m C δ Y v) := by
  refine (physical g hS).project (P := printMark n m C δ Y) ?_ ?_
  · intro p hp z hz
    exact g.data.mark_analytic ((regular g hS hp hz).2.self_of_nhds.1)
  intro p hp z hz hw
  have hm := (regular g hS hp hw).2
  have hc : Continuous (fun r : ℂ × ℂ => (r.1,(factor n:ℂ)*r.2)) := by fun_prop
  filter_upwards [(regular g hS hp hz).2,
    (hc.tendsto (p,z)).eventually hm,(physical g hS).law p hp _ hz hw] with r hx hy hh
  rw [hh]
  refine match_end g.data g.positive hx.1 hy.1 hh hx.2.2 ?_ ?_
  · have hb := (re_le_norm _).trans_lt hx.2.1
    push_cast;linarith [g.room,g.norm]
  have hb := (re_le_norm _).trans_lt hy.2.1
  push_cast;linarith [g.room,g.norm,g.positive]

/-- At each fixed primary period one product of open neighborhoods
works for every height and phase in the prescribed compact sets.
No uniform lower bound on the width of those neighborhoods is used. -/
theorem open_band (g : Frame n l m M C δ Y G v h ρ K D R)
    (hS : Window n l m C δ Y G v h ρ K D R S) (hk : IsCompact S)
    (ha : IsCompact A) (hs : A ⊆ ball (-1:ℂ) ρ) :
    ∃ B T, IsOpen B ∧ IsOpen T ∧ A ⊆ B ∧ S ⊆ T ∧
      Family (horn G) (factor n) B T (chart n m C δ Y v) ∧
      ∀ p ∈ B, ∀ w ∈ T, p ∈ ball (-1:ℂ) ρ ∧ potential (plane n p) 0 < w.re ∧
        ready n l m C δ Y p (raw n v p w) ∧
        chart n m C δ Y v p w ∈ ball (0:ℂ) (3/2) := by
  let U := {r : ℂ × ℂ | r.1 ∈ ball (-1:ℂ) ρ ∧ potential (plane n r.1) 0 < r.2.re ∧
    ready n l m C δ Y r.1 (raw n v r.1 r.2) ∧
    chart n m C δ Y v r.1 r.2 ∈ ball (0:ℂ) (3/2)}
  have hU : A ×ˢ S ⊆ interior U := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hh := raw_near g.data (ball_subset_ball g.fits (hs hp)) (z := z)
      ((g.free p (hs hp)).trans_le (hS.height z hz))
    filter_upwards [(regular g hS (hs hp) hz).2,hh,
      (continuousAt_fst (p := (p,z))).eventually (isOpen_ball.eventually_mem (hs hp))]
      with r hr h' hp'
    exact ⟨hp',h'.2,hr.1,hr.2.2⟩
  have hh := cylinder g hS
  have h₀ : Family (horn G) (factor n) A S (chart n m C δ Y v) :=
    ⟨fun p hp => hh.regular p (hs hp),fun p hp => hh.law p (hs hp)⟩
  obtain ⟨B,T,hb,ht,hb',ht',hbt,hf⟩ :=
    h₀.thicken ha hk isOpen_interior hU
  exact ⟨B,T,hb,ht,hb',ht',hf,fun p hp w hw => show (p,w) ∈ U from interior_subset (hbt ⟨hp,hw⟩)⟩

end LeanLibrary.ProjectedBand
