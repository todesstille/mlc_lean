module

public import LeanLibrary.ComplexDynamics.ReadingPhysicalMarks.Localization

/-! ReadingPhysicalMarks — Estimates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReadingPhysicalMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.FirstDiskChord LeanLibrary.RotationSheets LeanLibrary.SchlichtDiskBounds
open LeanLibrary.FixedCopyStart LeanLibrary.MarkContinuation LeanLibrary.ParentLogExpansion
variable {x : ℂ} {α : ℚ}

open LeanLibrary.MultiplierScales

/-- With the zero-based Lean angle convention, n indexes the last
angle, the copy has length n+1, and its own scale has index n+1. -/
structure Estimates (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (n : ℕ) (s : ℕ → ℝ) (R E t : ℝ) : Prop where
  positive : ∀ i, 0 < i → i ≤ n+1 → 0 < s i
  scales : ∀ i, 0 < i → i ≤ n+1 →
    |Real.log (s i) + 2*Real.log (chainPeriod θ i:ℝ) + Real.log ((θ 0).den:ℝ)| ≤
      Real.log 35 + 32/R * ∑ k ∈ Finset.range i, 1/((θ k).den:ℝ)
  ratio : ∀ i, 0 < i → i ≤ n →
    let a := s (i+1) * ((θ i).den:ℝ)^2 / s i
    1/17 ≤ a ∧ a ≤ 17 ∧ |a-1| ≤ 32*(1/((θ i).den:ℝ)/R) ∧
      |Real.log a| ≤ 32*(1/((θ i).den:ℝ)/R)
  lower : ∀ i ≤ n, s (i+1) * R / 544 ≤ diam (levelLocus S i)
  reading : ∀ i j, 0 < i → i ≤ j → j ≤ n →
    Reading (levelLocus S j) (levelMultiplier S i) E t (radius S i j)
  locate : ∀ i j, i+1 ≤ j → j ≤ n → radius S (i+1) j ≤ t → ∀ c ∈ levelLocus S j,
    let L := log (levelMultiplier S (i+1) c)
    dist c (r i) ≤ 68*s (i+1)*‖L‖ ∧
    dist c (r (i+1)) ≤ 68*s (i+1)*‖L-turnLog (θ (i+1))‖
  previous : ∀ i j, i+1 ≤ j → j ≤ n → radius S (i+1) j ≤ t → ∀ c ∈ levelLocus S j,
    let a := turnLog (θ i)
    let M := log (levelMultiplier S i c)
    let L := log (levelMultiplier S (i+1) c)
    let q := ((θ i).den:ℝ)
    ‖scaled a M q - L‖ ≤ E*‖L‖^2 ∧ L.re + q^2*M.re ≤ E*‖L‖^2 ∧
      M.re ≤ E*(‖L‖/q)^2 ∧ ‖M-a‖ ≤ 4*‖L‖/q^2

theorem construct (h : FromMain θ (H,r)) (d : Tower H θ w D δ (n+1))
    (hw : Blocks K θ w (n+1)) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hs : Signed θ n) (ha : ∀ i ≤ n, ‖(θ i:ℂ)‖ ≤ targetR δ/8) :
    Estimates S n (MultiplierScales.scale D) (targetR δ) (error δ) (threshold δ) := by
  have hh (i : ℕ) (hi : i < n+1) : ‖(θ i:ℂ)‖ ≤ targetR δ/2 :=
    (ha i (by omega)).trans (by linarith [target_pos e.regime.1.pos])
  have ht := (threshold_limits e).2.1
  constructor
  · exact fun _ hi hj => scale_pos h d hw e hi hj
  · exact fun _ hi hj => unit_scale h d hw e hh (fun i hi => hs i (by omega)) hi hj
  · intro i hi hin
    have hu := adjacent h d hw e hi (show i < n+1 by omega) (hh _ (by omega))
    rw [Complex.norm_ratCast,signed_angle (hs i hin)] at hu
    exact hu
  · exact fun _ hi => lower_diameter h d hw e S (by omega)
  · intro i j hi hij hj
    have hu := ParentLogExpansion.whole h e hw S hi hij (by omega) le_rfl
    exact ⟨hu.maximum,fun hb => hu.bend (hb.trans ht)⟩
  · exact fun _ _ hij hj hb _ hc => both_roots h d hw e S hij (by omega) hb hc
      (ha _ (hij.trans hj))
  · intro i j hij hj hb c hc
    have hu := below e.regime.1.pos (hb.trans ht)
    have h₁ := lifts h e hw d S hij (by omega) hu hc
    have h₂ := ParentLogExpansion.read h e hw d S hij (by omega) hu hc
    exact ⟨h₁.2.2,h₂.1,h₂.2.2⟩

end LeanLibrary.ReadingPhysicalMarks
