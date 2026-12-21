module

public import LeanLibrary.ComplexDynamics.UniformCopyRate.Lengths

/-! UniformCopyRate — Inputs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformCopyRate

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

open LeanLibrary.CopyLogScale

open LeanLibrary.LastBlockJump

/-- Part I data for the uniform criterion at a fixed depth. The reading
threshold is fixed before T, κ, K, C or the final word threshold. -/
structure Inputs (A : System) (d : ℕ) (B : ℝ) : Prop where
  positive : 0 < B
  short : Short d A.Q B
  start : AtDepth A d
  compare : ∀ {P : Plane} {n}, Valid A P n → Blocks A P n

theorem inputs (g : Across Q C) (hd : 0 < d) (hs : ∀ i ≤ d, Size i) :
    ∃ (A : System) (B : ℝ), Inputs A d B := by
  obtain ⟨Q',B,hb,h'⟩ := short_constants d hs
  obtain ⟨A,hq,hc,_,ht⟩ := at_depth (of_size hd (hs d le_rfl)) (max Q Q') C 0
  refine ⟨A,B,hb,?_,ht,?_⟩
  · intro P n hn hu hh
    exact h' hn hu (fun i hi => ((le_max_right ..).trans hq).trans_lt (hh i hi))
  · intro P n h
    exact blocks g hc h (fun i hi => ((le_max_left ..).trans hq).trans_lt (h.2 i hi))

/-- The two analytic hypotheses are conditional as in Part II.
The near exponent is a free parameter and the far sum is signed. -/
structure LossBounds (d : ℕ) (Q T κ K C α : ℝ) : Prop where
  k : 1 ≤ K
  cost : 0 ≤ C
  near : ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    Near P.q (U P n) n d K C α
  far : ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    Far P.q (row P n T κ) n d K

structure Prepared (A : System) (P : Plane) (n d : ℕ) (T κ K ρ : ℝ) : Prop where
  valid : Valid A P n
  large : High (32/A.R) P.angle n
  location : d < n → ∃ J, Location A P n d J T κ K ρ

theorem prepare (g : Inputs A d B) (hd : 1 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < ρ) (hr' : ρ < 1)
    (losses : LossBounds d Q T κ K C α) :
    ∃ Q' : ℝ, 4 ≤ Q' ∧ ∀ {P : Plane} {n}, Signed P.angle n → High Q' P.angle n →
      Prepared A P n d T κ K ρ := by
  obtain ⟨q,hq,hloc⟩ := locate ha hr hr' losses.k losses.cost hp
  let Z := max (max A.Q (T/κ)) (max (32/A.R) (max Q q))
  refine ⟨Z,hq.trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))),?_⟩
  intro P n hs hz
  have hh {x : ℝ} (he : x ≤ Z) : High x P.angle n :=
    fun i hi => he.trans_lt (hz i hi)
  have st := settings A ht hp hl hs (hh (le_max_left ..))
  have hg : High Q P.angle n := hh ((le_max_left ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  exact ⟨st.valid,hh ((le_max_left ..).trans (le_max_right ..)),fun hn =>
    hloc st g.start hd hn (hh ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..)))) (losses.near hs hg) (losses.far hs hg)⟩

end LeanLibrary.UniformCopyRate
