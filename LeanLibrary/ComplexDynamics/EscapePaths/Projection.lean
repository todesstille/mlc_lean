module

public import LeanLibrary.ComplexDynamics.EscapePaths.TipMatch

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.NearParabolicFamily LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

local notation "east" => Filter.comap Complex.re atTop
variable {G : ℂ → ℂ}

theorem reflected_start (h : Parametrization Qzero Z) (hz : u ∈ rightSide b) :
    -start Z (u+b) ∈ basin ∧ turn (coord (-start Z (u+b))) = turn u := by
  obtain ⟨hb,he,_⟩ := identifies h (right_mem hz)
  have hq : Q (-start Z (u+b)) = Q (start Z (u+b)) := by simp [quadraticMap]
  have hn : -start Z (u+b) ∈ basin := (basin_invariant _).mp
    (by rw [hq]; exact (basin_invariant _).mpr hb)
  have H := congrArg coord hq
  rw [abel hn,abel hb,he,add_left_inj] at H
  have hh : turn b = 1 := turn_one_iff.mpr ⟨b,rfl⟩
  unfold turn at hh
  exact ⟨hn,by rw [H,turn,turn,mul_add,Complex.exp_add,hh,mul_one]⟩

theorem DownLift.project_right (h : DownLift Y E) (i : Inverse lower lowerDomain Y)
    (hZ : Parametrization Qzero Z) (hr : far r ⊆ rightSide b)
    (hh : AnalyticOnNhd ℂ G (far r)) (ht : ∀ z ∈ far r, trace (G z) = -start Z (z+b))
    (he : EqOn G E (far r ∩ down)) :
    AnalyticOnNhd ℂ (turn ∘ G) (far r) ∧ MapsTo (turn ∘ G) (far r) firstDomain ∧
    (∀ z ∈ far r, renorm (turn (G z)) = turn z) ∧
      EqOn (turn ∘ G) (mirror Y) (far r ∩ down) := by
  have ha := turn_jet.1.comp hh (fun _ _ => mem_univ _)
  have hg (z : ℂ) (hz : z ∈ far r) : G z ∈ region := by
    change trace (G z) ∈ basin
    rw [ht z hz]; exact (reflected_start hZ (hr hz)).1
  have hc : EqOn (turn ∘ G) (mirror Y) (far r ∩ down) :=
    fun z hz => by rw [comp_apply,he hz,h.sheet _ hz.2]
  refine ⟨ha,?_,?_,hc⟩
  · let z : ℂ := ↑(r+1)-I
    have hz : z ∈ far r ∩ down := by simp [far,down,z]
    have hm : (turn ∘ G) z ∈ firstDomain := by
      rw [hc hz]; exact i.inside (high_conj.mpr hz.2)
    have hp : (turn ∘ G) '' far r ⊆ projected := by
      rintro _ ⟨w,hw,rfl⟩
      exact Or.inr ⟨_,hg w hw,rfl⟩
    apply image_subset_iff.mp
    change (turn ∘ G) z ∈ connectedComponentIn projected 0 at hm
    rw [firstDomain,connectedComponentIn_eq hm]
    exact ((far_convex r).isPreconnected.image _ ha.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hz.1) hp
  · intro z hz
    rw [semiconjugacy (hg _ hz),turn_horn,ht z hz]
    exact (reflected_start hZ (hr hz)).2

end LeanLibrary.EscapePaths
