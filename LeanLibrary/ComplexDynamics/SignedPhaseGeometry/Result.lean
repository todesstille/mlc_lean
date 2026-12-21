module

public import LeanLibrary.ComplexDynamics.SignedPhaseGeometry.Orientation

/-! SignedPhaseGeometry — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedPhaseGeometry

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

theorem signed_geometry (hs : Start 1) :
    ∃ Q : ℝ, FirstPhaseGeometry.threshold ≤ Q ∧
    ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ},
      FromMain θ (H,r) → Signed θ 1 → High Q θ 1 →
      ∀ T : ∀ i, LevelSector (chainPeriod θ) H θ r i,
        ∀ j ≥ 1, ∀ c ∈ levelLocus T j,
        Geometry (face (θ 0) (1-(T 0).f c)) (face (θ 0) c) (θ 0).den (θ 1).den := by
  obtain ⟨Q,hQ,hg⟩ := initial_error hs
  refine ⟨Q,hQ,?_⟩
  intro θ H r h hu hh T j hj c hc
  obtain ⟨he,hf,hm⟩ := marked h hc
  have hp := hQ.trans (hh 0 (by decide)).le
  have hq : (32:ℝ) ≤ (θ 1).den := by
    linarith [FirstPhaseGeometry.large,hh 1 le_rfl]
  exact of_error hp hq (hu 0 (by decide)) he hm (by rw [sub_sub_cancel,hf])
    (hg h hu hh T j hj c hc)

open LeanLibrary.PeriodicDiskAvoidance

def cut := outer (1/5) 34 FirstPhaseGeometry.speed 5

theorem Geometry.avoids {p : ℕ} (g : Geometry a c p Q) (hp : 3 ≤ p)
    (hu : ‖u‖=1) (hd : u^(2^p:ℕ)=u)
    (hl : DynamicalRays.Lands (seriesAt c) u (1-a)) (hx : 0 < x) :
    DynamicalRays.dynRay (seriesAt c) u x ∉ region a (-a.im) cut := by
  rw [← g.parameter] at hl ⊢
  exact dividing g.actual hp g.size.upper hu hd hl hx

end LeanLibrary.SignedPhaseGeometry
