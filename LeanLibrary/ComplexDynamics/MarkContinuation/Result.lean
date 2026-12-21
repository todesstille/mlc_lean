module

public import LeanLibrary.ComplexDynamics.MarkContinuation.Parent

/-! MarkContinuation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkContinuation

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.ParentLogExpansion

/-- Start with a bound of order q⁻² and absorb the height-dependent
factor in the threshold. Both the absolute 8 and the centered q⁻²
estimate are retained, also on every deeper copy. -/
theorem finite_start {s B : ℝ} {P : ℂ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p i) (H i) δ P) (ha : (θ i:ℂ) ∈ ball 0 δ)
    (hs : 0 < s) (hB : B < ((θ i).den:ℝ))
    (ht : ‖turnLog (θ i)‖ ≤ 7/((θ i).den:ℝ))
    (ht' : 8/((θ i).den:ℝ) ≤ 1) (hd : 8/((θ i).den:ℝ) < ‖kappa‖*δ)
    (hc : ∀ u ∈ ball 0 δ, s*‖kappa*u - turnLog (θ i)‖ ≤
      dist (param (P u)) (param (P (θ i))))
    (hb : diam (levelLocus S i) ≤ s*(B/((θ i).den:ℝ)^2)) :
    ∀ j ≥ i, radius S i j < 8/((θ i).den:ℝ) ∧
      ∀ c ∈ levelLocus S j, ‖log (levelMultiplier S i c)-turnLog (θ i)‖ ≤
        B/((θ i).den:ℝ)^2 := by
  let q := ((θ i).den:ℝ)
  have hp : 0 < q := by unfold q; exact_mod_cast (θ i).den_pos
  have hh : ‖turnLog (θ i)‖ < 8/q := ht.trans_lt (div_lt_div_of_pos_right (by norm_num) hp)
  have he : param (P (θ i)) = r i := (anchor h S hn ha (hh.le.trans ht')).1
  have h₀ := guard (v := id) (A := param ∘ P) h S hn ha hh ht' hd (fun _ _ => analyticAt_id)
    (fun _ hu => (param_analytic _).comp (hn.analytic _ hu)) EventuallyEq.rfl
  have aux {x u : ℂ} (hx : x ∈ levelLocus S i) (hu : u ∈ ball 0 δ)
      (hx' : x = param (P u)) : ‖kappa*u-turnLog (θ i)‖ ≤ B/q^2 := by
    have hu' := hc _ hu
    rw [← hx',he] at hu'
    exact le_of_mul_le_mul_left (hu'.trans ((dist_le_diam_of_mem
      (copy_compact S i).isBounded hx (copy_mem S i)).trans hb)) hs
  have h₁ : ∀ c ∈ levelLocus S i, ∀ u ∈ ball 0 δ, ‖kappa*u‖ = 8/q →
      id c ≠ (param ∘ P) u := by
    intro c hx u hu ht₀ heq
    have hl := aux hx hu heq
    have hq : B/q^2 < 1/q := by
      rw [sq,← div_div,div_lt_div_iff_of_pos_right hp,div_lt_one hp]
      exact hB
    have h₂ := norm_le_norm_sub_add (kappa*u) (turnLog (θ i))
    rw [ht₀] at h₂
    change ‖turnLog (θ i)‖ ≤ 7/q at ht
    have hlt := h₂.trans_lt (add_lt_add_of_lt_of_le (hl.trans_lt hq) ht)
    rw [← add_div,show (1:ℝ)+7=8 by norm_num] at hlt
    exact hlt.false
  obtain ⟨hl,hh'⟩ := h₀ h₁
  intro j hj
  refine ⟨(radius_decreases h S le_rfl hj).trans_lt hl,?_⟩
  intro c hx
  have hm := level_nesting h S hj hx
  have hu : coordinate S i c ∈ ball 0 δ := by
    rw [mem_ball_zero_iff,coordinate,norm_div,div_lt_iff₀ kappa_pos,mul_comm]
    exact (point_le h le_rfl hm).trans_lt (hl.trans hd)
  have hv := aux hm hu (hh' c hm).eq_of_nhds
  rwa [kappa_coord] at hv

end LeanLibrary.MarkContinuation
