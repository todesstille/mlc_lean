module

public import LeanLibrary.ComplexDynamics.OrbitClockIdentity.Identity

/-! OrbitClockIdentity — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitClockIdentity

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

open LeanLibrary.MovingFlight

theorem along {F : ℂ → ℂ → ℂ} {V : ℂ → Set ℂ} {s : ℂ}
    (d : Sheet F V) (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s)
    (hx : g s ∈ V (f s)) : AnalyticAt ℂ (fun a => F (f a) (g a)) s := by
  let U (a : ℂ) := {z | AnalyticAt ℂ f a ∧ z ∈ V (f a)}
  have hh : Sheet (F ∘ f) U := by
    refine ⟨?_,fun a z hz => d.horizontal _ _ hz.2,?_,fun a => (d.injective _).mono
      (fun _ hz => hz.2)⟩
    · intro a z hz
      have ha : ContinuousAt (fun p : ℂ × ℂ => (f p.1,p.2)) (a,z) :=
        (hz.1.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
      exact ((continuousAt_fst (p := (a,z))).eventually hz.1.eventually_analyticAt).and
        (ha.eventually (d.domain _ _ hz.2))
    intro a z hz
    exact (d.vertical _ _ hz.2).comp hz.1
  exact hh.along hg ⟨hf,hx⟩

def phase (e : ℂ) (k : ℕ) := phaseOf ∘ TurnQuotient.detune e k
def mark (n m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) :=
  sheet ∘ lastMark G (input n m M C δ Y) e k
def finalPoint (n m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s : ℂ) :=
  row n Y (phase e k s) (mark n m M C δ Y G e k s)

theorem aligned (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) :
    AnalyticOnNhd ℂ (plane n ∘ phase e k) (disc D) ∧
    AnalyticOnNhd ℂ (finalPoint n m M C δ Y G e k) (disc D) ∧
    ∀ s ∈ disc D,
      let a := phase e k s
      let z := mark n m M C δ Y G e k s
      1 < z.re ∧ z.re < 2 ∧ related (plane n a) (plane n a) (row n Y a z) := by
  obtain ⟨ha,hb⟩ := sheet_on_disc (g.ports.markings g.data g.fits) b he hk
  have hh : AnalyticOnNhd ℂ (phase e k) (disc D) :=
    fun s hs => (regular_phase _).comp (regular (by linarith [b.large]) hs _ _)
  have hu (s : ℂ) (hs : s ∈ disc D) : phase e k s ∈ ball (-1:ℂ) δ :=
    ball_subset_ball g.fits (centered.mpr (b.offset he hk hs))
  refine ⟨fun s hs => (g.data.parameter (hu _ hs)).comp (hh _ hs),?_,?_⟩
  · intro s hs
    obtain ⟨hl,hr,_⟩ := hb s hs
    apply along g.data.sheet (hh s hs) (ha s hs)
    exact ⟨hu _ hs,hl,hr.trans_le (by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) l])⟩
  intro s hs a z
  obtain ⟨hl,hr,hc⟩ := hb s hs
  have hy : z.re < 2 := hr
  have ha' : a ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hw := (g.data.width_bound (hu _ hs)).1
  have hm : 2+(l:ℝ) ≤ width n C a+1 := by
    unfold a
    linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m]
  have hz : Reading n l C Y a (row n Y a z) z := by
    refine ⟨0,by simpa using (show 1 ≤ z.re from hl.le),?_,by simp [row]⟩
    simp only [Nat.cast_zero,add_zero]
    linarith
  have hh' := lift g.data (hu s hs) hm (g.data.read (g.x _ ha').1) hz hc
  exact ⟨hl,hr,critical_link (j := M*(n+1)) hh'.related⟩

end LeanLibrary.OrbitClockIdentity
