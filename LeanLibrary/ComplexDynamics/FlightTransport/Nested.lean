module

public import LeanLibrary.ComplexDynamics.FlightVariation.Result

/-! Transfer from arbitrary moving entries through a long central flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightTransport

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

/-- Let n tend to infinity at each fixed offset m, then let m tend to infinity. -/
def nested := (atTop : Filter ℕ).curry (atTop : Filter ℕ)

theorem second_time : Tendsto (@Prod.snd ℕ ℕ) nested atTop := by
  intro S h
  exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

theorem first_time : Tendsto (@Prod.fst ℕ ℕ) nested atTop := by
  intro S h
  exact eventually_curry_iff.mpr (Eventually.mono h fun _ hs => Eventually.of_forall fun _ => hs)

theorem twice {E : Type*} [TopologicalSpace E] {p : E} {f : ℕ → ℕ → E} {g : ℕ → E}
    (h : ∀ m, Tendsto (f m) atTop (𝓝 (g m))) (hg : Tendsto g atTop (𝓝 p)) :
    Tendsto (fun j : ℕ × ℕ => f j.1 j.2) nested (𝓝 p) := by
  intro V hV
  obtain ⟨S,hi,ho,hs⟩ := mem_nhds_iff.mp hV
  apply eventually_curry_iff.mpr
  filter_upwards [hg.eventually (ho.eventually_mem hs)] with m hm
  exact (h m).eventually ((ho.eventually_mem hm).mono fun _ hv => hi hv)

def out (m : ℕ) := exitValue (Ultrafilter.of atTop) m

theorem out_pos (m : ℕ) : 0 < out m := exit_pos (Ultrafilter.of_le _) m

theorem out_limit (m : ℕ) :
    Tendsto (fun n => flight n (n+1-m)) atTop (𝓝 (out m)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun L hl => ?_
  have he : out m = exitValue L m := by
    unfold out exitValue
    rw [correct hl,correct (Ultrafilter.of_le _)]
  rw [he]
  exact exit_limit hl m

theorem early_zero : Tendsto (fun j : ℕ × ℕ => flight j.2 j.1) nested (𝓝 0) :=
  twice (f := fun m n => flight n m) entry_limit entry_zero

theorem late_zero : Tendsto (fun j : ℕ × ℕ => flight j.2 (j.2+1-j.1)) nested (𝓝 0) :=
  twice (f := fun m n => flight n (n+1-m)) out_limit (slow_end (Ultrafilter.of_le _))

end LeanLibrary.FlightTransport
