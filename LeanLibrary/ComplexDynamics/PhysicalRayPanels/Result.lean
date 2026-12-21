module

public import LeanLibrary.ComplexDynamics.PhysicalRayPanels.Corner

/-! PhysicalRayPanels — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalRayPanels



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D W : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

open LeanLibrary.ClosedWindowDigits

open LeanLibrary.RescaledWindows LeanLibrary.BinarySheetShift LeanLibrary.SheetAddresses
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodExtension LeanLibrary.HalfPlaneSheets
variable {p : ℕ} {M : ℂ} {V : ℂ → ℂ}
local notation "𝓐" => Atlas e p M V (seriesAt e)
local notation "𝓕" => Family e p M V (seriesAt e)

open LeanLibrary.SheetProfiles

open LeanLibrary.PhysicalInversion LeanLibrary.KoenigsGerms LeanLibrary.StabilizedBranches
open LeanLibrary.LiftDifferentials LeanLibrary.ExteriorPiece

open LeanLibrary.PhysicalSheetOrbit
variable (R : TraceData c e p M V)

theorem journey (d : 𝓕) (hz : z ∈ panel) (n k : ℕ) :
    (quadraticMap c)^[(R.m+1)*n] (prior R d (n+k) (argAt R z) (htAt R z)) =
      prior R d k (argAt R z) (htAt R z) :=
  prior_apply R d n k _ (args R hz).2.1

theorem finish (d : 𝓕) (hz : z ∈ panel) (n : ℕ) :
    (quadraticMap c)^[(R.m+1)*n] (prior R d n (argAt R z) (htAt R z)) =
      targetAt R z := by
  simpa only [add_zero,prior_zero,target_eq] using journey R d hz n 0

theorem clock_le {d f : 𝓕} {l : ℕ} (hz : z ∈ panel)
    (hw : w ∈ SideRectangles.strip (ratio R))
    (he : prior R d n (argAt R z) (htAt R z) = prior R f l (argAt R w) (htAt R w)) :
    n ≤ l := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n = l+(j+1) := ⟨n-(l+1),by omega⟩
  subst n
  apply exclusion R d hz hw j
  rw [← journey R d hz l (j+1),he,finish R f (included hw)]

theorem recover_word {d f : 𝓕} (hz : z ∈ panel)
    (he : prior R d n (argAt R z) (htAt R z) = prior R f n (argAt R z) (htAt R z)) :
    word R.A d n = word R.A f n := by
  obtain ⟨hs,ht⟩ := args R hz
  have ha := angle_mem R d n hs
  have hb := angle_mem R f n hs
  have hp := height_positive R n ht.1
  obtain ⟨hw,_⟩ := identify R ha hp hb hp he
  have hd := (word_trace R.data.wake (word R.A d n) hs).mp rfl
  have hf := (word_trace R.data.wake (word R.A f n) hs).mp (congrArg direction hw)
  funext i
  exact (read_digit R.data.wake (hd.2 i)).symm.trans (read_digit R.data.wake (hf.2 i))

/-- The two visits have the same age, endpoint, and every intervening digit. -/
theorem recover {d f : 𝓕} {l : ℕ} (hz : z ∈ SideRectangles.strip (ratio R))
    (hw : w ∈ SideRectangles.strip (ratio R))
    (he : prior R d n (argAt R z) (htAt R z) = prior R f l (argAt R w) (htAt R w)) :
    n = l ∧ z = w ∧ word R.A d n = word R.A f n := by
  have hn := le_antisymm (clock_le R (included hz) hw he) (clock_le R (included hw) hz he.symm)
  subst l
  have hh := finish R d (included hz) n
  rw [he,finish R f (included hw)] at hh
  have hh' := target_inj R (included hw) (included hz) hh
  subst w
  exact ⟨rfl,rfl,recover_word R (included hz) he⟩

end LeanLibrary.PhysicalRayPanels
