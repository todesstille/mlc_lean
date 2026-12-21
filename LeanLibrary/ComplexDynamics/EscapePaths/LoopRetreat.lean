module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopPassage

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

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}


theorem PassageCharts.avoids_zero (h : PassageCharts F D Y U L A₀)
    (hw : w ∈ outlet (L-1)) : Y w ≠ 0 := by
  have hw' : w ∈ outlet L := lt_trans hw (show L-1 < L by linarith)
  have he : w+1 ∈ outlet L := by
    change (w+1).re < L
    rw [add_re,one_re]; exact lt_sub_iff_add_lt.mp hw
  intro hn
  have hh := h.start _ hw' he
  rw [hn,h.fixed] at hh
  have hi := h.univalent hw' he (hn.trans hh)
  exact one_ne_zero (α := ℂ) (by linear_combination -hi)

theorem PassageCharts.small_left (h : PassageCharts F D Y U L A₀) (hk : IsCompact K)
    (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ w ∈ K,
      w-n ∈ outlet L ∧ ‖Y (w-n)‖ < ε := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hc : OutgoingRigidity.Chart Y L := ⟨h.outgoing,h.univalent⟩
  have ht := (h.back 0).norm
  rw [norm_zero] at ht
  filter_upwards [hc.disks 0,outlet_left (L-1) 0,ht.eventually (gt_mem_nhds (half_pos he)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (128*M))] with n hn hs hx hu w hw
  have hh : w-n ∈ ball (0-n:ℂ) ((1/64)*((n:ℝ)/2)) := by
    rw [mem_ball,dist_sub_right,dist_zero_right]
    change 128*M < (n:ℝ) at hu
    have hb : ‖w‖ ≤ M := hM w hw
    linarith
  have hv := omitted hn (D := {(0:ℂ)}ᶜ) (fun _ hz => h.avoids_zero (hs hz))
    (show (0:ℂ) ∉ ({(0:ℂ)}ᶜ) by simp) le_rfl hh
  have hpos := hn.positive
  have hm := hs (ball_subset_ball (show 1/64*((n:ℝ)/2) ≤ (n:ℝ)/2 by linarith) hh)
  have hi := dist_triangle (Y (w-n)) (Y (0-n)) 0
  simp only [dist_zero_right] at hi hv
  change ‖Y (0-(n:ℂ))‖ < ε/2 at hx
  exact ⟨lt_trans hm (show L-1 < L by linarith),by linarith [norm_nonneg (Y (0-n))]⟩

theorem loopClock_neg (b : J → ℂ) (hx : 0 ≤ x₀) (c : ℂ) (i : ℕ) :
    ∃ t : J, ∃ n : ℕ, i ≤ n ∧ loopClock b (-x₀) - c - i = b t - c - n := by
  let k := ⌊-x₀⌋
  have hk : k ≤ 0 := by exact_mod_cast (Int.floor_le (-x₀)).trans (neg_nonpos.mpr hx)
  refine ⟨tick (-x₀),i+(-k).toNat,Nat.le_add_right ..,?_⟩
  have he : (((-k).toNat:ℕ):ℂ) = -(k:ℂ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
  rw [loopClock_floor,Nat.cast_add,he]
  dsimp only [k]
  ring

theorem PassageCharts.loop_left (h : PassageCharts F D Y U L A₀) (hb : Continuous b)
    (c : ℂ) (he : 0 < ε) : ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      let w := loopClock b (-x)-c-i
      w ∈ outlet L ∧ ‖Y w‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.small_left
    (isCompact_range (hb.sub (continuous_const (y := c)))) he)
  filter_upwards [eventually_ge_atTop N] with i hi x hx
  obtain ⟨t,n,hn,hh⟩ := loopClock_neg b hx c i
  rw [hh]
  exact hN _ (hi.trans hn) _ (mem_range_self t)

end LeanLibrary.EscapePaths
