module

public import LeanLibrary.ComplexDynamics.RotationTree.Induction

/-! Diameter bounds for an open portion of the physical child in the rotation plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

def half (R : ℝ) := ball (0:ℂ) R ∩ {z | 0 < z.im}

def cap (P : ℂ → ℂ) (R : ℝ) := P '' half R

theorem turn_inside (hu : 0 < u.im) : turn u ∈ disk := by
  rw [disk,mem_ball_zero_iff,turn,norm_exp,Real.exp_lt_one_iff]
  simp [kappa]
  positivity

theorem vertical (h : 0 < r) : (r:ℂ) * I ∈ half (2*r) := by
  refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos h]
    linarith
  simpa

theorem point (h : 0 < r) : ((r/2:ℝ):ℂ)*I ∈ half r := by
  simpa only [show 2*(r/2) = r by ring] using vertical (half_pos h)

theorem Node.part (h : Node p V r P) (hr : 0 < r) :
    IsConnected (cap P r) ∧ MapsTo param (cap P r) V := by
  have hc : Convex ℝ (half r) := (convex_ball _ _).inter (convex_halfSpace_gt imLm.isLinear _)
  have he : IsConnected (half r) := ⟨⟨_,point hr⟩,hc.isPreconnected⟩
  refine ⟨he.image P (h.analytic.continuousOn.mono inter_subset_left),?_⟩
  obtain ⟨a,H,rfl,e,hh⟩ := h.physical
  rintro _ ⟨z,hz,rfl⟩
  rw [show param (P z) = H (turn z) from hh (show z ∈ upper r from ⟨hz.1,(show 0 < z.im from hz.2).le⟩)]
  exact e.inside.backward (turn_inside hz.2)

theorem cap_upper (hp : 0 < p) (d : Bounds P r p n)
    (hx : x ∈ cap P r) (hy : y ∈ cap P r) :
    dist x y ≤ 2^n*(2*r)/(p:ℝ)^2 := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [dist_eq_norm,le_div_iff₀ (by positivity)]
  exact (d x hx.1 y hy.1).1.trans (mul_le_mul_of_nonneg_left
    (by linarith [norm_sub_le x y,mem_ball_zero_iff.mp hx.1,mem_ball_zero_iff.mp hy.1])
    (by positivity))

theorem cap_diameter (hp : 0 < p) (hr : 0 < r) (d : Bounds P r p n) :
    r/(4*2^n)/(p:ℝ)^2 ≤ diam (cap P r) ∧ diam (cap P r) ≤ 2^n*(2*r)/(p:ℝ)^2 := by
  have hh : Bornology.IsBounded (cap P r) :=
    isBounded_iff.mpr ⟨_,fun _ hx _ hy => cap_upper hp d hx hy⟩
  refine ⟨?_,diam_le_of_forall_dist_le (by positivity) (fun _ hx _ hy => cap_upper hp d hx hy)⟩
  let z : ℂ := ((r/2:ℝ):ℂ)*I
  let w : ℂ := ((r/2/2:ℝ):ℂ)*I
  have hz : z ∈ half r := point hr
  have hw : w ∈ half r :=
    ⟨ball_subset_ball (half_le_self hr.le) (point (half_pos hr)).1,(point (half_pos hr)).2⟩
  have hd : ‖z-w‖ = r/4 := by
    unfold z w
    rw [← sub_mul,norm_mul,norm_I,mul_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    ring
  have he := (d z hz.1 w hw.1).2
  rw [hd] at he
  apply le_trans _ (dist_le_diam_of_mem hh (mem_image_of_mem P hz) (mem_image_of_mem P hw))
  rw [dist_eq_norm,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith

end LeanLibrary.RotationTree
