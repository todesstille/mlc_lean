module

public import LeanLibrary.ComplexDynamics.FixedDepth.Fixed

/-! FixedDepth — Family. -/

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

def Tame (s : ℕ → Sample n M) :=
  ∃ a b : ℝ, 0 < a ∧ ∃ᶠ t in atTop, a ≤ (s t).mass ∧ (s t).mass ≤ b

structure Family (s : ℕ → Sample n M) : Prop where
  regular : ∀ i ≤ n, Regular (fun t => (s t).word i)
  vanishes : ∀ i ≤ n, 0 < i → Tendsto (fun t => ((s t).ang i:ℂ)) atTop (𝓝 0)

variable {s : ℕ → Sample n M}

theorem tame_fixed (hs : ∀ t, ∀ i ≤ n, (s t).ang i = (s 0).ang i) : Tame s := by
  obtain ⟨K,hK,hh⟩ := compare_samples
  have hp : 0 < K := by linarith
  refine ⟨(s 0).mass/K,K*(s 0).mass,div_pos (s 0).mass_pos hp,?_⟩
  apply Eventually.frequently
  refine Eventually.of_forall fun t => ⟨?_,hh _ _ (hs t)⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact hh _ _ (fun i hi => (hs t i hi).symm)

theorem Family.leading (hs : Family s) (i) (hi : i ≤ n) (hp : 0 < i) :
    ∃ (d : ℕ → ℤ) (W : ℕ → List ℤ), Escapes d ∧ Regular W ∧
      ∀ t, (s t).word i = d t :: W t := by
  apply (hs.regular i hi).leading (fun t => (s t).nonempty i hi) (fun t => (s t).valid i hi)
  simpa only [offset,Sample.read _ _ hi] using (hs.vanishes i hi hp)

theorem Family.final_split (hs : Family s) (hne : ¬Tame s) :
    ∃ (L : ℕ → List ℤ) (d : ℕ → ℤ) (W : List ℤ),
      Regular L ∧ Escapes d ∧ Valid W ∧
      (∀ t, Valid (L t)) ∧ ∀ t, (s t).word n = L t ++ d t::W := by
  rcases (hs.regular n le_rfl).last with ⟨W,hW⟩|⟨L,d,W,hL,hd,h⟩
  · cases n with
    | zero =>
      exfalso
      apply hne
      apply tame_fixed
      intro t i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [← (s t).read _ le_rfl,← (s 0).read _ le_rfl,hW t,hW 0]
    | succ n =>
      obtain ⟨d,V,hd,_,he⟩ := hs.leading (n+1) le_rfl (Nat.succ_pos _)
      obtain ⟨t,ht⟩ := (hd.large (|(d 0:ℝ)|+1)).exists
      have hh := (he t).symm.trans ((hW t).trans ((hW 0).symm.trans (he 0)))
      rw [(List.cons.inj hh).1] at ht
      linarith
  have hv (t) : Valid (L t ++ d t::W) := (h t) ▸ (s t).valid n le_rfl
  refine ⟨L,d,W,hL,hd,?_,?_,h⟩
  · exact fun a ha => hv 0 a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
  exact fun t a ha => hv t a (List.mem_append.mpr (Or.inl ha))

end LeanLibrary.FixedDepth
