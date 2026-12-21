module

public import LeanLibrary.ComplexDynamics.JointTransit.Result

/-! Compact trapping of limiting orbits gives genuine physical capture. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursCapture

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

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

open LeanLibrary.JointTransit

/-- The state before every required passage lies in the incoming basin.
The final value may be outside it. -/
def ready (t : ℂ) (k : ℕ) (w : ℂ) :=
  ∀ i < k, (lavaurs t)^[i] w ∈ basin

def late (p : ℕ × ℂ) (k : ℕ) := (pass p.1 p.2)^[k]

theorem iterates {ι : Type*} {l : Filter ι} {f : ι → ℕ} {a b : ι → ℂ}
    (hn : Tendsto f l atTop) (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 w))
    (hr : ready t k w) :
    Tendsto (fun i => (pass (f i) (a i))^[k] (b i)) l (𝓝 ((lavaurs t)^[k] w)) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have hh := ih (fun i hi => hr i (by omega))
    have hg := hn.prodMk (ha.prodMk_nhds hh)
    have hj := (transit_joint (hr k (Nat.lt_succ_self k)) t).comp hg
    simp only [comp_def] at hj
    rw [iterate_succ_apply']
    exact hj.congr fun i => (iterate_succ_apply' _ _ _).symm

theorem returns (hr : ready t k w) :
    Tendsto (fun p : (ℕ × ℂ) × ℂ => late p.1 k p.2)
      ((atTop ×ˢ 𝓝 t) ×ˢ 𝓝 w) (𝓝 ((lavaurs t)^[k] w)) :=
  iterates (tendsto_fst.comp tendsto_fst) (tendsto_snd.comp tendsto_fst) tendsto_snd hr

theorem enter (hr : ready t k 0) :
    Tendsto (fun p : ℕ × ℂ => late p k 0) (atTop ×ˢ 𝓝 t) (𝓝 ((lavaurs t)^[k] 0)) :=
  iterates tendsto_fst tendsto_snd tendsto_const_nhds hr

theorem compact_eventually {ι : Type*} {l : Filter ι} {P : ι → ℂ → Prop}
    (hc : IsCompact K) (h : ∀ w ∈ K, ∀ᶠ p in l ×ˢ 𝓝 w, P p.1 p.2) :
    ∀ᶠ i in l, ∀ w ∈ K, P i w := by
  refine hc.induction_on (p := fun S => ∀ᶠ i in l, ∀ w ∈ S, P i w) (by simp) ?_ ?_ ?_
  · intro S T hi ht
    exact ht.mono fun i hh w hw => hh w (hi hw)
  · intro S T hs ht
    filter_upwards [hs,ht] with i hi hj
    exact fun w hw => hw.elim (hi w) (hj w)
  intro w hw
  obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp (h w hw)
  exact ⟨{z | B z},mem_nhdsWithin_of_mem_nhds hB,hA.mono fun _ hi _ hz => hH hi hz⟩

end LeanLibrary.LavaursCapture
