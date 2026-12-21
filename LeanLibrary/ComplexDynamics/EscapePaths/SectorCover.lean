module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutgoingZero

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

/-- The only basepoint information needed to cover a sector is one
backwards orbit converging to the fixed point. -/
theorem outlet_sector (h : Drift F a) (hc : OutgoingRigidity.Chart U C₀)
    (hn : ∀ z ∈ outlet C₀, U z ≠ 0)
    (he : ∀ z ∈ outlet C₀, z+1 ∈ outlet C₀ → F (U z) = U (z+1))
    (ht : Tendsto (fun n : ℕ => U (w-n)) atTop (𝓝 0)) :
    OutSector F U (outlet C₀) a := by
  let R (z : ℂ) := reverseTime a (U z)
  have hc' : OutgoingRigidity.Chart R (C₀-1) := by
    have hs : outlet (C₀-1) ⊆ outlet C₀ := fun z hz =>
      lt_trans (show z.re < C₀-1 from hz) (by linarith)
    refine ⟨fun z hz => (analyticAt_const.fun_mul (hc.regular z (hs hz))).inv
      (mul_ne_zero h.1 (hn z (hs hz))),?_⟩
    intro x hx y hy he
    exact hc.injective (hs hx) (hs hy) (mul_left_cancel₀ h.1 (inv_injective he))
  have hs : Tendsto (fun n : ℕ => R (w-(n+1:ℕ)) - R (w-n)) atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ => U (w-(n+1:ℕ))) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨ht.comp (tendsto_add_atTop_nat 1),?_⟩
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (outlet_center C₀ w)]
        with n hh using hn _ hh.1
    apply (h.2.comp ht').congr'
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (outlet_center C₀ w)] with n hh
    simp only [comp_apply,R]
    rw [he _ hh.1 hh.2,Nat.cast_succ,← sub_sub,sub_add_cancel]
  have ha : ∀ᶠ n : ℕ in atTop, ‖R (w-n)-n‖ ≤ 1/512*(n:ℝ) := by
    have hh := uniform_drift (T := fun n (_ : ℂ) => R (w-n))
      (M := {0}) (fun _ => continuousOn_const) isCompact_singleton
      (by norm_num : (0:ℝ) < 1/512)
      ((Metric.tendsto_nhds.mp hs _ (by norm_num : (0:ℝ) < 1/512/2)).mono
        fun _ h _ _ => by rw [← dist_eq_norm]; exact h.le)
    exact hh.mono fun _ h => h _ (mem_singleton _)
  refine ⟨1/512,by norm_num,?_⟩
  filter_upwards [ha,hc'.disks w,outlet_left (C₀-1) w,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 256),
    Metric.tendsto_nhds.mp hs _ (by norm_num : (0:ℝ) < 1/2)]
    with n ha hd hsub hl hv z _ hm
  have hp : 0 < (n:ℝ) := by linarith
  have hr : reverseTime a z ∈ R '' ball (w-n) ((n:ℝ)/2) := by
    by_contra hb
    have hτ : 4/(n:ℝ) ≤ 1/64 := by rw [div_le_iff₀ hp]; linarith
    have hb' : w-((n+1:ℕ):ℂ) ∈ ball (w-n) (4/(n:ℝ)*((n:ℝ)/2)) := by
      rw [mem_ball,dist_eq_norm,Nat.cast_succ,
        show w-((n:ℂ)+1)-(w-n) = -1 by ring,norm_neg,norm_one]
      rw [show 4/(n:ℝ)*(n/2) = 2 by field_simp;ring]
      norm_num
    have hh := omitted hd (mapsTo_image R _) hb hτ hb'
    have hh' : dist (R (w-n)) (reverseTime a z) ≤ (n:ℝ)/256 := by
      rw [← dist_eq_norm] at ha hm
      exact (dist_triangle_right _ _ (n:ℂ)).trans (by linarith)
    have hu := hh.trans (mul_le_mul_of_nonneg_left hh' (by positivity))
    rw [show 16*(4/(n:ℝ))*((n:ℝ)/256) = 1/4 by field_simp;ring,dist_eq_norm] at hu
    rw [dist_eq_norm] at hv
    have H := norm_sub_norm_le (1:ℂ) (R (w-(n+1:ℕ))-R (w-n))
    rw [norm_one,norm_sub_rev (1:ℂ)] at H
    linarith
  obtain ⟨u,hu,hu'⟩ := hr
  have hh : u.re < C₀-1 := hsub hu
  have hm' : u ∈ outlet C₀ := show u.re < C₀ by linarith
  have hm'' : u+1 ∈ outlet C₀ := by change (u+1).re < C₀; rw [add_re,one_re]; linarith
  have he' : U u = z := mul_left_cancel₀ h.1 (inv_injective hu')
  exact ⟨u,hm',he',hm'',by rw [← he',he _ hm' hm'']⟩

end LeanLibrary.EscapePaths
