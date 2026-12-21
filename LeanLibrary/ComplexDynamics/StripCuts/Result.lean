module

public import LeanLibrary.ComplexDynamics.StripCuts.Push

/-! StripCuts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StripCuts

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude LeanLibrary.TranslatedBands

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


variable {W : List ℤ} {i j : ℤ} {X Y : Set ℂ} {B₀ ρ t : ℝ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

theorem choices (hr : 0 < r) (hk : 2 ≤ K) :
    ∃ D : ℝ, K ≤ D ∧ 1+1/(r/2) ≤ D ∧
      ∀ t : ℝ, 1 ≤ t → ∀ u : ℝ, D*t < u →
        K+t < u ∧ 4*t+4 ≤ u ∧ 5*t ≤ r/2*(u-2)^2 ∧ D < u := by
  let D := K+10+10/r
  have hp : 0 < 10/r := by positivity
  refine ⟨D,by unfold D;linarith,?_,?_⟩
  · rw [show (1:ℝ)/(r/2) = 2/r by ring]
    unfold D
    linarith [div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) hr.le]
  intro t ht u hu
  have h₀ : D ≤ D*t := le_mul_of_one_le_right (by unfold D;linarith) ht
  have hh : K ≤ K*t := le_mul_of_one_le_right (by linarith) ht
  have ha : 0 ≤ 10/r*t := by positivity
  refine ⟨by unfold D at hu;linarith,by unfold D at hu;linarith,?_,h₀.trans_lt hu⟩
  have hv : 3 ≤ u := by unfold D at h₀ hu;linarith
  have hb : 10/r*t ≤ u-2 := by unfold D at hu;linarith
  calc
    5*t = r/2*(10/r*t) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- It is enough to pass from two tangent disks to the far edge of the
strip off the selected closed wake. These continua may enter M. -/
theorem two_links :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ B > 0, ∃ ρ > 0, ∃ C > 1, ∃ R > 0,
    ∀ {ang mH roots}, FromMain ang (mH,roots) →
      ∀ n : ℕ, (∀ i < n, Written K (ang i)) →
      ∃ P, Node (chainPeriod ang n) (mH n) R P ∧ Bounds P R (chainPeriod ang n) n ∧
        ∀ E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i,
        ∀ {L : List ℤ} {m : ℤ} {W : List ℤ} {t : ℝ}, LargeList K L → Valid W →
          1 ≤ t → K*t < |(m:ℝ)| → ang n = ratio (L ++ m::W) →
          Passage ((param ∘ P ∘ window L m) ⁻¹' side E n) t B ρ →
          ∀ y, param y = roots n → ∀ D, BoundedLimb y D →
            diam D ≤ C*t*(size W:ℝ)^2*2^(n+1) /
              (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) := by
  obtain ⟨R,hR,K,hK,B,hB,ρ,hρ,hh⟩ := translated_bands
  obtain ⟨C,hC,hc⟩ := traps
  obtain ⟨k,hk,hk',hf⟩ := choices hR hK
  refine ⟨k,hK.trans hk,B,hB,ρ,hρ,(5:ℝ)*C,by linarith,R,hR,?_⟩
  intro ang mH roots h n hw
  have hu (i) (hi : i < n) : Written K (ang i) := by
    obtain ⟨m,L,hm,he⟩ := hw i hi
    exact ⟨m,L,fun a ha => hk.trans_lt (hm a ha),he⟩
  obtain ⟨P,hn,hb,hp⟩ := hh h n hu
  refine ⟨P,hn,hb,?_⟩
  intro E L m W t hl hW ht hm he ha y hy D hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf t ht _ hm
  have hv : LargeList K L := fun a hh => hk.trans_lt (hl a hh)
  have hv' : Valid L := fun a hh => hK.trans (hv a hh).le
  obtain ⟨_,hs,hi⟩ := hp E hv hW ht h₁ he
  have hx := pushed (P := P) (X := side E n) hB hρ ht hv' hW h₂
    (fun z hz hc => (hs z hz hc).1) (fun j hj hne => (hi j hj (integer_ne hW hne)).2) ha
  have hfit := radius_fits hv' hW (hK.trans (hk.trans h₄.le)) hR h₃
    (fit hR (hK.trans hk) hk' hl hW h₄)
  simp only [offset,size,← he] at hfit hx
  apply (hc h E hn hb hfit hx hy hd).trans
  rw [den_product,chainPeriod,Nat.cast_mul,mul_pow]
  exact le_of_eq (by unfold size;ring)

end LeanLibrary.StripCuts
