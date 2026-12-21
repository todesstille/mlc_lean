module

public import LeanLibrary.ComplexDynamics.EscapePaths.Lower

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

def down := {z : ℂ | z.im < 0}
theorem down_open : IsOpen down := isOpen_lt continuous_im continuous_const

theorem down_convex : Convex ℝ down := by
  have he : flip (high 0) = down := by ext z; simp [down,high,flip]
  rw [← he]
  exact (high_convex 0).linear_preimage conjCLE.toLinearMap

theorem down_conj : conj u ∈ down ↔ u ∈ high 0 := by simp [high,down]
theorem high_conj : conj u ∈ high 0 ↔ u ∈ down := by simp [high,down]
theorem down_one (hu : u ∈ down) : u+1 ∈ down := by simpa [down] using hu

/-- A logarithmic lift in the upper normalization. Its argument moves
to the right in the lower half-plane. -/
structure DownLift (Y E : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ E down
  inside : MapsTo E down region
  sheet : ∀ z ∈ down, turn (E z) = mirror Y z
  value : ∀ z ∈ down, turn (horn (E z)) = turn z

theorem Inverse.downLift (h : Inverse lower lowerDomain Y) : ∃ E, DownLift Y E := by
  have hm := flip_hol h.hol (high_open 0)
  rw [show flip (high 0) = down by ext z; exact high_conj] at hm
  have hd (z : ℂ) (hz : z ∈ down) : mirror Y z ∈ firstDomain :=
    h.inside (high_conj.mpr hz)
  have he (z : ℂ) (hz : z ∈ down) : renorm (mirror Y z) = turn z := by
    have H := congrArg (conj : ℂ → ℂ) (h.right _ (high_conj.mpr hz))
    change conj (conj (renorm (mirror Y z))) = conj (turn (-conj z)) at H
    simpa [mirror_rotation,angleMirror] using H
  have hn (z : ℂ) (hz : z ∈ down) : mirror Y z ≠ 0 := by
    intro hh
    exact Complex.exp_ne_zero _ ((he z hz).symm.trans (by rw [hh,renorm_zero]))
  have hi : -I ∈ down := by simp [down]
  obtain ⟨E,hE,_,hh⟩ := lift_turn down_open down_convex hm hn hi (projects (hn _ hi))
  have hr : MapsTo E down region := by
    intro z hz
    rcases (connectedComponentIn_subset _ _ (hd z hz) : mirror Y z ∈ projected) with h|⟨t,ht,ht'⟩
    · exact (hn z hz h).elim
    exact (deck ht ((hh z hz).trans ht'.symm)).1
  refine ⟨E,hE,hr,hh,fun z hz => ?_⟩
  rw [← semiconjugacy (hr hz),hh _ hz,he _ hz]

theorem DownLift.shift (h : DownLift Y E) (hu : u ∈ down) :
    horn (E (u+1)) = horn (E u) + 1 := by
  let f (z : ℂ) := horn (E z) - z
  have hf : ContinuousOn f down :=
    (HornNormalization.analytic.continuousOn.comp h.hol.continuousOn h.inside).sub continuousOn_id
  have he (z : ℂ) (hz : z ∈ down) : turn (f z) = 1 := by
    unfold f
    rw [turn,mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact h.value z hz
  have hh := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn down_convex.isPreconnected
    ((continuousOn_const (c := kappa)).mul hf)
    (continuousOn_const (c := kappa*f u))
    (fun z hz => Subtype.ext ((he z hz).trans (he u hu).symm)) hu rfl (down_one hu)
  have H : f (u+1) = f u := mul_left_cancel₀ kappa_size.2.2 hh
  unfold f at H
  linear_combination H

theorem Inverse.nonperiodic (h : Inverse lower lowerDomain Y) :
    ∃ z ∈ high 0, Y (z+1) ≠ Y z := by
  let : (atHeight).NeBot := height_neBot
  by_contra! hh
  obtain ⟨a,ha,hl⟩ := periodic_limit lower_no_puncture lower_sheet.bd one_pos h.hol h.inside
    (by simpa using hh)
  have ht := (lower_sheet.hol _ ha).continuousAt.tendsto.comp hl
  obtain ⟨z,hz,hz',hz''⟩ := ((above 0).and
    ((ht.norm.eventually (gt_mem_nhds (lt_add_one _))).and
      (large_target.eventually (eventually_gt_atTop (‖lower a‖+1))))).exists
  change ‖lower (Y z)‖ < _ at hz'
  rw [h.right z hz] at hz'
  exact lt_asymm hz' hz''

end LeanLibrary.EscapePaths
