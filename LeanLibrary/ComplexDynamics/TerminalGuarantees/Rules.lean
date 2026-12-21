module

public import LeanLibrary.ComplexDynamics.TerminalGuarantees.Prefix

/-! TerminalGuarantees — Rules. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalGuarantees

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.UniformCopyRate LeanLibrary.FiniteLimbScale LeanLibrary.DropCover
variable {d n i j : ℕ} {Q C T κ K B ρ L α : ℝ} {A : System} {P : Plane}

open LeanLibrary.PreprintInputs
open LeanLibrary.TruncatedMarks LeanLibrary.LevelDebits
variable {m l h r : ℕ} {u t y : ℕ → ℝ} {D v : ℝ}
open LeanLibrary.TransferLoss

/-- A common predicate of retained pairs at each time. It applies to the
entire copy. In particular there is no parameter index in the choice of l. -/
structure Rules (t : ℕ → ℝ) (m h r : ℕ) (D : ℝ)
    (keep : ℕ → ℕ → ℝ → Prop) : Prop where
  positive : 0 < D
  room : ∀ j, m ≤ j → j < h → D ≤ t j
  previous : ∀ k l v, k < r → m < l → l < h → 0 ≤ v → v ≤ t l →
    keep k l v → keep k (l-1) (t (l-1))
  advance : ∀ k l v, k < r → m ≤ l → l < h → D ≤ v → v ≤ t l →
    keep k l v → keep (k+1) l (v-D)

variable {keep : ℕ → ℕ → ℝ → Prop} {Z : ℝ}

def carried (t : ℕ → ℝ) (m h : ℕ) (keep : ℕ → ℕ → ℝ → Prop) (k : ℕ) (Z : ℝ) :=
  Z ≤ 0 ∨ ∃ l v, m ≤ l ∧ l < h ∧ 0 ≤ v ∧ v ≤ t l ∧ keep k l v ∧ Z ≤ value t m l v

theorem step (g : Rules t m h r D keep) (hi : i < r) (hz : carried t m h keep i Z) :
    carried t m h keep (i+1) (Z-2*D) := by
  have hd := g.positive
  rcases hz with hh|⟨l,v,hl,hh,hv,ht,hk,hz⟩
  · exact Or.inl (by linarith)
  by_cases hp : D ≤ v
  · refine Or.inr ⟨l,v-D,hl,hh,by linarith,by linarith,g.advance i l v hi hl hh hp ht hk,?_⟩
    unfold value at *
    linarith
  rcases hl.eq_or_lt with rfl|hl
  · simp [value] at hz
    exact Or.inl (by linarith)
  obtain _|l := l
  · omega
  have ha := g.previous i (l+1) v hi hl hh hv ht hk
  have hc := g.room l (by omega) (by omega)
  refine Or.inr ⟨l,t l-D,by omega,by omega,by linarith,by linarith,
    g.advance i l _ hi (by omega) (by omega) hc le_rfl ha,?_⟩
  rw [value,Finset.sum_Ico_succ_top (by omega : m ≤ l)] at hz
  unfold value
  linarith

theorem transport (g : Rules t m h r D keep) (hz : carried t m h keep 0 Z) :
    ∀ i ≤ r, carried t m h keep i (Z-2*D*i) := by
  intro i
  induction i with
  | zero => intro _;simpa using hz
  | succ i ih =>
    intro hi
    rw [Nat.cast_succ,show Z-2*D*(i+1:ℝ) = Z-2*D*i-2*D by ring]
    exact step g hi (ih (by omega))

end LeanLibrary.TerminalGuarantees
