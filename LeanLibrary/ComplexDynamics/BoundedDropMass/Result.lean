module

public import LeanLibrary.ComplexDynamics.BoundedDropMass.Moments

/-! BoundedDropMass — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropMass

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

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

theorem qloss (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i) (hp : 0 ≤ ρ)
    (hr : ρ < 1) (g : Predecessors q f u n L ρ) (hu : u ≤ n)
    (hb : ∑ j ∈ Finset.Ico u n, f j ≤ B*mass q n)
    (hh : ∀ j ∈ Finset.Ico u n, cap D ρ < q j ∧ 4*B*Real.log (q j) ≤ q j) :
    ∑ j ∈ Finset.Ico u n, q j ≤ 4*B * mass q u := by
  have he (j) (hj : j ∈ Finset.Ico u n) : q j ≤ 2*f j := by
    obtain ⟨hl,hn⟩ := Finset.mem_Ico.mp hj
    rcases g j hl hn with h1|⟨k,hk⟩
    · exact h1
    exact False.elim ((hh j hj).1.not_ge (link_cap h hd hq hp hr hn hk))
  have hs := Finset.sum_le_sum he
  rw [← Finset.mul_sum] at hs
  have ht := Finset.sum_le_sum (s := Finset.Ico u n) fun j hj => (hh j hj).2
  rw [← Finset.mul_sum,Finset.sum_Ico_eq_sub _ hu] at ht
  change 4*B * (mass q n - mass q u) ≤ _ at ht
  linarith

/-- Only the terminal interval needs the extra D-dependent threshold
for the sum of denominators. -/
theorem extra_threshold (D ρ B : ℝ) :
    ∃ Q : ℝ, ∀ x > Q, cap D ρ < x ∧ 4*B*Real.log x ≤ x := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (log_absorb (4*B) (by norm_num : (0:ℝ)<1))
  refine ⟨max Q (cap D ρ),fun x hx => ⟨(le_max_right ..).trans_lt hx,?_⟩⟩
  simpa only [Real.rpow_one] using hQ x ((le_max_left ..).trans hx.le)

structure Terminal (A : System) (P : Plane) (n d J : ℕ) (T κ K α ρ C : ℝ) : Prop where
  cut : Cut P.q κ (LeanLibrary.TruncatedMarks.row P n T κ) n d J
  read : P.rad 0 J n ≤ A.t
  rate : P.rad 0 J n ≤ (2/κ)/P.q J
  budget : Budget P.q (farDebit P.q (LeanLibrary.TruncatedMarks.row P n T κ) d K κ)
    (J+1) n d K α (2/κ*C) (8*K/κ)
  pred : Predecessors P.q (farDebit P.q (LeanLibrary.TruncatedMarks.row P n T κ) d K κ)
    (J+1) n (4*K) ρ

theorem terminal (g : Inputs A d B) (hd : 1 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < ρ)
    (losses : LossBounds d Q T κ K C α) :
    ∃ Q' : ℝ, 4 ≤ Q' ∧ ∀ {P : Plane} {n}, Signed P.angle n → High Q' P.angle n →
      d < n → Valid A P n ∧ ∃ J, Terminal A P n d J T κ K α ρ C := by
  obtain ⟨q,hq,hw⟩ := predecessors ha hr losses.k (mul_nonneg (by positivity : 0 ≤ 2/κ) losses.cost)
  let N := max (max A.Q (T/κ)) (max q Q)
  refine ⟨N,hq.trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro P n hs hz hn
  have hh {x : ℝ} (he : x ≤ N) : High x P.angle n := fun i hi => he.trans_lt (hz i hi)
  have st := LeanLibrary.TruncatedMarks.settings A ht hp hl hs (hh (le_max_left ..))
  have hg := hh ((le_max_right ..).trans (le_max_right ..) : Q ≤ N)
  obtain ⟨J,hJ,h1,hb⟩ := debit st g.start hd hn losses.cost (zero_le_one.trans losses.k)
    (losses.near hs hg) (losses.far hs hg)
  exact ⟨st.valid,J,hJ,h1.1,h1.2,hb,hw
    (fun i hi => ((le_max_left ..).trans (le_max_right ..)).trans (hz i hi.le).le) hd hb⟩

end LeanLibrary.BoundedDropMass
