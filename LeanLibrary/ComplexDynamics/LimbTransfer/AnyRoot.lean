module

public import LeanLibrary.ComplexDynamics.LimbTransfer.Move

/-! Lower diameter estimates through any lift of a satellite parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

theorem move_limb (hr : SmallAngles r) (hp : 0 < p) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den V θ (D,param x))
    (h : IsConnected S) (ht : MapsTo param S D) (hx : x ∈ closure S)
    (hy : param y = param x) (hd : ∀ u ∈ S, ∀ v ∈ S, dist u v < r) :
    ∃ B, BoundedLimb y B ∧ InjOn param (insert y B) ∧ param '' S ⊆ param '' B ∧
      diam S ≤ 40 * diam B := by
  obtain ⟨m,z,ξ,η,f,_,e⟩ := sector_of_step hp hq (angle_order θ) hs
  obtain ⟨b,hb,hb'⟩ := (component_iff (locus_eq _)).mp hs.1
  change D = _ at hb'
  have hm : D ⊆ mandelbrotSet := by
    rw [hb']
    exact (connectedComponentIn_subset _ _).trans ((locus_interior _).trans interior_subset)
  have he := wake_outside e.wake (not_cusp hp hq hs.2)
  have hc := (closed_wake_continuum e.wake).1
  have hw : MapsTo param S (closedWake ξ η (param x)) :=
    fun _ hu => ⟨hm (ht hu),subset_closure (e.child (ht hu))⟩
  have hv : param x ∈ closedWake ξ η (param x) := by
    rw [wake_formula e.wake];exact mem_insert _ _
  obtain ⟨T,hT,hy',hi,hl⟩ := move hr h hx hy he hc hw hv hd
  have hu : MapsTo param T D :=
    mapsTo_iff_image_subset.mpr (hi ▸ mapsTo_iff_image_subset.mp ht)
  rw [← hy] at hs
  obtain ⟨B,hB,hT',hi'⟩ := satellite_limb hp hq hs hT hu hy'
  exact ⟨B,hB,hi',hi ▸ image_mono hT',hl B hB.1 hT'⟩

theorem shrink_cap {R : ℝ} (h : Node p D R P) (hs : r ≤ R) : Node p D r P := by
  obtain ⟨a,H,he,e,hh⟩ := h.physical
  exact ⟨h.period,h.analytic.mono (ball_subset_ball hs),h.injective.mono (ball_subset_ball hs),
    a,H,he,e,fun _ hz => hh (show _ ∈ upper R from ⟨ball_subset_ball hs hz.1,hz.2⟩)⟩

theorem product_lower (h : FromMain ang (mH,roots)) (n : ℕ) :
    (2:ℝ)^n ≤ (chainPeriod ang n:ℝ)^2 := by
  induction n with
  | zero => simp [chainPeriod]
  | succ n ih =>
    have hk : (2:ℝ) ≤ (ang n).den := by exact_mod_cast (show 2 ≤ _ from h.2.large n)
    rw [chainPeriod,Nat.cast_mul,mul_pow,pow_succ (2:ℝ)]
    exact mul_le_mul ih (by nlinarith) (by norm_num) (sq_nonneg _)

end LeanLibrary.LimbTransfer
