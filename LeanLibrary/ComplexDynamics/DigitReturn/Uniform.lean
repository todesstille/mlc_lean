module

public import LeanLibrary.ComplexDynamics.DigitReturn.Step

/-! Uniform thresholds before the family, digit, and end are selected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DigitReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The parameter radius is fixed once. The same constants work for mixed
strings of top and bottom steps of arbitrary length. -/
def Regime (C : ℝ) (l : ℕ) (μ r K : ℝ) :=
  SmallAngles r ∧ 0 < K ∧
  ∀ F Ω, DiskFamily F Ω r → ∀ s, Sign s → ∀ m : ℤ, K < |(m:ℝ)| →
    ∃ G Φ, Step F Ω r s m G Φ l μ C

theorem regimes :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, ∃ r K, Regime C l μ r K := by
  obtain ⟨C,hC,h⟩ := SignedFamily.operators
  obtain ⟨R,hR⟩ := angle_radius
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro μ
  obtain ⟨δ,hδ,op,φ,ret⟩ := hl μ
  let r := min R δ
  have hr := shrink hR (lt_min hR.pos hδ) (min_le_left _ _)
  have hd : r/2 ≤ δ := (half_le_self hr.pos.le).trans (min_le_right _ _)
  obtain ⟨K,hK⟩ := eventually_large hr.pos
  refine ⟨r,max K 1,hr,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro F Ω fam s hs m hm
  have hh : Large r m := hK m (by
    rw [← ofReal_intCast,norm_real,Real.norm_eq_abs]
    exact (le_max_left ..).trans_lt hm)
  have a := change hr fam.holomorphic hs hh
  have e := ret (a.inputs hr fam.holomorphic fam.based hd) s hs
  exact ⟨_,_,hs,hh,a,recenter a e⟩

theorem Regime.increase (d : Regime C l μ r K) {K' : ℝ} (hk : K ≤ K') :
    Regime C l μ r K' :=
  ⟨d.1,d.2.1.trans_le hk,fun F Ω h s hs m hm => d.2.2 F Ω h s hs m (hk.trans_lt hm)⟩

end LeanLibrary.DigitReturn
