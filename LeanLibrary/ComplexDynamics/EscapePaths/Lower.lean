module

public import LeanLibrary.ComplexDynamics.EscapePaths.Mirror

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

theorem mirror_ball : flip (ball (0:ℂ) r) = ball 0 r := by
  ext z; simp [flip,mem_ball]

theorem DisksAt.reflected (d : DisksAt F D 1) : DisksAt (mirror F) (flip D) 1 := by
  obtain ⟨R,hR,δ,hδ,hh⟩ := d
  refine ⟨R,hR,δ,hδ,?_⟩
  intro x hx hFX
  have he (z : ℂ) : dist (conj z) 1 = dist z 1 := by simpa using dist_conj_conj z 1
  have hz : F (conj x) ∈ ball 1 δ := by
    change dist (conj (F (conj x))) 1 < δ at hFX
    rwa [he] at hFX
  obtain ⟨g,d,hg,⟨u,hu,hu'⟩,hp⟩ := hh _ hx hz
  have hb (z : ℂ) (h : z ∈ ball (0:ℂ) R) : conj z ∈ ball (0:ℂ) R :=
    show z ∈ flip (ball 0 R) by rwa [mirror_ball]
  have ha := flip_hol d.analytic isOpen_ball
  rw [mirror_ball] at ha
  refine ⟨mirror g,⟨hR,ha,?_⟩,?_,⟨conj u,hb _ hu,by simp [mirror,hu']⟩,?_⟩
  · intro y hy z hz h
    have H := d.injective (hb _ hy) (hb _ hz) (by simpa [mirror] using congrArg (conj : ℂ → ℂ) h)
    simpa using congrArg (conj : ℂ → ℂ) H
  · intro z hz
    simpa [mirror,flip] using hg (hb _ hz)
  · intro z hz
    simpa [mirror,he] using hp (conj z) (hb z hz)

/-- Lower-end normalization. In the upper coordinates used for the
quadratic horn the target will travel to the right in the lower half-plane. -/
def lower := mirror renorm
def lowerDomain := flip firstDomain

theorem lower_sheet : Sheet lower lowerDomain := first_sheet.reflected
theorem lower_disks : DisksAt lower lowerDomain 1 := first_disks.reflected
theorem lower_no_puncture : NoPuncture lowerDomain := first_no_puncture.reflected

theorem lower_solution {f : ℂ → ℂ} (ho : IsOpen S) (hc : Convex ℝ S)
    (hf : AnalyticOnNhd ℂ f S) (hm : ∀ t ∈ S, f t ∉ lowerDomain)
    (hu : u ∈ S) (hv : v ∈ Fiber lower lowerDomain (f u) k) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g S ∧ g u = v ∧
      ∀ t ∈ S, g t ∈ Fiber lower lowerDomain (f t) k :=
  lower_sheet.solve lower_disks ho hc hf hm hu hv

end LeanLibrary.EscapePaths
