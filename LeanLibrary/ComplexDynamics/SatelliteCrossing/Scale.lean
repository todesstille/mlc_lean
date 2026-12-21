module

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Reciprocal
public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! SatelliteCrossing — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteCrossing

open Complex Function Set Filter Metric Topology
open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BlockFraction
open LeanLibrary.HighTypeLimb LeanLibrary.RotationSheets LeanLibrary.RotationTree
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteNesting LeanLibrary.PhysicalDiskTower
open LeanLibrary.FixedCopyStart LeanLibrary.PrimaryCascade LeanLibrary.LimbParameterTransfer
variable {ang : ℕ → ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ}
variable {n d : ℕ} {m : ℤ} {θ : ℚ} {R C K r B : ℝ} {a b z : ℂ}
variable {P F : ℂ → ℂ} {γ : ℝ → ℂ} {S : Set ℂ}
open LeanLibrary.FiniteLimbScale LeanLibrary.LimbSheets LeanLibrary.ClosedWake
open LeanLibrary.TowerBarrier LeanLibrary.MarkedWake LeanLibrary.BottomCut

/-- At a given height the chart and crossing must be supplied together.
They may vary with the entire word. There is no prescribed ray label. -/
def Supplied (ang : ℕ → ℚ) (mH : ℕ → Set ℂ) (n : ℕ) (R C : ℝ) :=
  ∃ P, Node (chainPeriod ang n) (mH n) R P ∧ Bounds P R (chainPeriod ang n) n ∧
    Crossing (P ∘ window [] (digitOf (ang n))) C

def Supply (n : ℕ) :=
  ∃ R > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ Q : ℝ, ∀ {ang mH roots}, FromMain ang (mH,roots) →
    Signed ang n → High Q ang n → Supplied ang mH n R C

theorem absolute_digit (hs : θ.num = 1 ∨ θ.num = -1) :
    |(digitOf θ:ℝ)| = (θ.den:ℝ) := by
  rcases hs with he|he <;> simp [digitOf,he]

/-- A single threshold works for every sign pattern and arbitrarily
unbalanced denominators. The factor 2^(n+1) is kept explicit. -/
theorem rotation :
    ∃ K : ℝ, 1 < K ∧ ∀ {R : ℝ}, 0 < R → ∃ A : ℝ, 2 ≤ A ∧
    ∀ {n : ℕ} {C : ℝ}, 1 ≤ C → ∀ {ang mH roots}, FromMain ang (mH,roots) →
      Signed ang n → A*C < ((ang n).den:ℝ) → Supplied ang mH n R C →
      UpperAt ang roots n (K*C*2^(n+1)) := by
  obtain ⟨K,hK,hh⟩ := finite_upper
  refine ⟨K,hK,?_⟩
  intro R hR
  obtain ⟨A,hA,hA',ha⟩ := StripCuts.choices hR (le_refl 2)
  refine ⟨A,hA,?_⟩
  intro n C hC ang mH roots h hs hq hu
  obtain ⟨P,hP,hb,hx⟩ := hu
  have hm := absolute_digit (hs n le_rfl)
  rw [← hm] at hq
  obtain ⟨_,h₂,h₃,h₄⟩ := ha C hC _ hq
  have he : ang n = ratio ([] ++ digitOf (ang n)::[]) :=
    ((signed_blocks (K := 0) ang (n := n+1)
      (fun i hi => hs i (by omega))
      (fun i _ => by exact_mod_cast (ang i).den_pos)) n (by omega)).2.2.symm
  have hv : Valid [] := by simp [Valid]
  have hi := StripCuts.fit hR hA hA' (L := []) (m := digitOf (ang n))
    (by simp [LargeList]) hv h₄
  rw [offset,← he] at hi
  have hp : Prefix ang mH roots (n+1) := ⟨h.1,fun i _ => h.2.attaches i⟩
  intro y hy V hV
  have hd := hh hp (fun i _ => h.2.large i) hP hb he hv hv hC h₂ hR h₃ hi hx hy hV
  simpa only [den_product,size,ratio,Rat.den_zero,Nat.cast_one,one_pow,mul_one] using hd

end LeanLibrary.SatelliteCrossing
