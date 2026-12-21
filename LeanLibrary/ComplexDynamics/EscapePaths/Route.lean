module

public import LeanLibrary.ComplexDynamics.EscapePaths.Transfer

public import LeanLibrary.ComplexDynamics.MovingPhase.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

def tubePath (b : J → ℂ) (r : ℝ) : Set (J × ℂ) :=
  {z | z.2 ∈ closedBall (b z.1) r}

/-- The uniqueness disk is deliberately four times the displacement.
It allows two independently constructed paths to be joined exactly. -/
structure Route (P : J → ℂ → ℂ) (b : J → ℂ) (r : ℝ) (f : J → ℂ) : Prop where
  pos : 0 < r
  cont : Continuous f
  near : ∀ t, dist (f t) (b t) ≤ r/2
  root : ∀ t, P t (f t) = 0
  only : ∀ t, ∀ z ∈ closedBall (b t) (2*r), P t z = 0 → z = f t

theorem Route.join {g : J → ℂ} {t s : J}
    (h : Route P b r f) (h' : Route T q R g) (ht : b t = q s)
    (he : ∀ z, P t z = T s z) : f t = g s := by
  rcases le_total r R with hl|hl
  · exact h'.only _ _ (mem_closedBall.mpr (by rw [← ht]; linarith [h.near t, h.pos]))
      (by rw [← he,h.root])
  · exact (h.only _ _ (mem_closedBall.mpr (by rw [ht]; linarith [h'.near s, h'.pos]))
      (by rw [he,h'.root])).symm

def timePoint (t : J) : ℂ := ↑(t.val)
def timeIndex (z : ℂ) : J := projIcc 0 1 zero_le_one z.re

theorem timePoint_cont : Continuous timePoint := continuous_ofReal.comp continuous_subtype_val
theorem timeIndex_cont : Continuous timeIndex := continuous_projIcc.comp continuous_re
@[simp] theorem time_inverse (t : J) : timeIndex (timePoint t) = t := by
  simp [timeIndex,timePoint,projIcc_val]

theorem route (h : Window F V K r δ) (hb : Continuous b) (hm : ∀ t, b t ∈ K)
    (hp : ∀ t, AnalyticOnNhd ℂ (P t) (closedBall (b t) (2*r)))
    (hc : ContinuousOn (uncurry P) (tubePath b r))
    (he : ∀ t, ∀ z ∈ closedBall (b t) (2*r), ‖P t z - (F z - F (b t))‖ ≤ δ*r/4) :
    ∃ f, Route P b r f := by
  let A := b ∘ timeIndex
  let G := P ∘ timeIndex
  have ha : MapsTo A univ K := fun _ _ => hm _
  have hg : ContinuousOn (uncurry G) (tube A univ r) :=
    hc.comp (timeIndex_cont.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      (fun _ hz => hz.2)
  obtain ⟨g,hs,hg',_⟩ := h.parameter ha (hb.comp timeIndex_cont).continuousOn
    (fun z _ => hp (timeIndex z)) hg (fun z _ => he (timeIndex z))
  refine ⟨g ∘ timePoint,hs.pos,(continuousOn_univ.mp hg').comp timePoint_cont,?_,?_,?_⟩
  · intro t; simpa [A] using hs.distance _ (mem_univ (timePoint t))
  · intro t; simpa [G] using hs.equation _ (mem_univ (timePoint t))
  · intro t; simpa [G,A] using hs.unique _ (mem_univ (timePoint t))

end LeanLibrary.EscapePaths
