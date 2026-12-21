module

public import LeanLibrary.ComplexDynamics.BlockWindow.Result

/-! Compactness of finite signed satellite addresses. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedDepth

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ} {d : ℕ → ℤ} {w : ℕ → List ℤ} {M : ℕ} {φ : ℕ → ℕ}

def Escapes (d : ℕ → ℤ) := Tendsto d atTop atTop ∨ Tendsto d atTop atBot

def Controlled (d : ℕ → ℤ) := (∃ a, ∀ t, d t = a) ∨ Escapes d

theorem Escapes.subseq (hd : Escapes d) (hp : StrictMono φ) : Escapes (d ∘ φ) :=
  hd.imp (fun h => h.comp hp.tendsto_atTop) (fun h => h.comp hp.tendsto_atTop)

theorem Controlled.subseq (hd : Controlled d) (hp : StrictMono φ) : Controlled (d ∘ φ) := by
  rcases hd with ⟨a,ha⟩|hh
  · exact Or.inl ⟨a,fun t => ha (φ t)⟩
  exact Or.inr (hh.subseq hp)

theorem Escapes.large (hd : Escapes d) (C : ℝ) :
    ∀ᶠ t in atTop, C ≤ |(d t:ℝ)| := by
  obtain ⟨z,hz⟩ := exists_int_gt C
  rcases hd with h|h
  · filter_upwards [h.eventually (eventually_ge_atTop z)] with t ht
    exact hz.le.trans ((Int.cast_le.mpr ht).trans (le_abs_self _))
  filter_upwards [h.eventually (eventually_le_atBot (-z))] with t ht
  have he : z ≤ -(d t) := by omega
  exact hz.le.trans (le_abs.mpr (Or.inr (by exact_mod_cast he)))

theorem extract_digit (d : ℕ → ℤ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Controlled (d ∘ φ) := by
  by_cases hp : ∀ n : ℕ, ∃ᶠ k in atTop, (n:ℤ) ≤ d k
  · obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently hp
    refine ⟨φ,hφ,Or.inr (Or.inl (tendsto_atTop.mpr ?_))⟩
    intro b
    filter_upwards [eventually_ge_atTop b.toNat] with i hi
    exact le_trans (by omega) (h i)
  by_cases hn : ∀ n : ℕ, ∃ᶠ k in atTop, d k ≤ -(n:ℤ)
  · obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently hn
    refine ⟨φ,hφ,Or.inr (Or.inr (tendsto_atBot.mpr ?_))⟩
    intro b
    filter_upwards [eventually_ge_atTop (-b).toNat] with i hi
    exact le_trans (h i) (by omega)
  obtain ⟨a,ha⟩ := not_forall.mp hp
  obtain ⟨b,hb⟩ := not_forall.mp hn
  have hw : ∀ᶠ t in atTop, ∃ i ∈ Icc (-(b:ℤ)) a, d t = i := by
    filter_upwards [not_frequently.mp ha,not_frequently.mp hb] with t ht ht'
    exact ⟨d t,⟨by omega,by omega⟩,rfl⟩
  obtain ⟨i,_,hi⟩ := (frequently_exists_finite (finite_Icc _ _)).mp hw.frequently
  obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently (P := fun _ t => d t = i) (fun _ => hi)
  exact ⟨φ,hφ,Or.inl ⟨i,h⟩⟩

end LeanLibrary.FixedDepth
