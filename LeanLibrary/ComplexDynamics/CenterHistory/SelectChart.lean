module

public import LeanLibrary.ComplexDynamics.CenterHistory.Select

/-! CenterHistory — SelectChart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterHistory

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

/-- Uniform in every solution in the contact disk. Ultimately the
initial segment follows the indicated preimage at any fixed depth. -/
theorem match_seed (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℂ, ‖t+1‖ ≤ 1/Real.pi → picture N t = -8/27 →
      initial N n t = seed n (axis centerMark) (angle N t) := by
  by_contra hn
  let Bad := fun N : ℕ => ∃ t : ℂ, ‖t+1‖ ≤ 1/Real.pi ∧ picture N t = -8/27 ∧
    initial N n t ≠ seed n (axis centerMark) (angle N t)
  have hh : ∃ᶠ N in atTop, Bad N := by
    apply (not_eventually.mp hn).mono
    intro N h
    push Not at h
    exact h
  have := frequently_iff_neBot.mp hh
  obtain ⟨L,hL⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {N | Bad N})
  obtain ⟨hl,hu⟩ := le_inf_iff.mp hL
  have hv : ∀ᶠ N in (L : Filter ℕ), Bad N := le_principal_iff.mp hu
  choose! U hU using fun N (h : Bad N) => h
  obtain ⟨z,hz,h₀⟩ := (isCompact_closedBall (-1:ℂ) (1/Real.pi)).ultrafilter_le_nhds (L.map U)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact hv.mono fun N h => mem_closedBall.mpr
          (by rw [dist_eq_norm,sub_neg_eq_add];exact (hU N h).1))
  have ht : Tendsto U (L : Filter ℕ) (𝓝 z) := by rw [Ultrafilter.coe_map] at h₀;exact h₀
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hz
  have he := match_limit hl ht hz (hv.mono (fun N h => (hU N h).2.1)) n
  obtain ⟨N,hN,he'⟩ := (hv.and he).exists
  exact (hU N hN).2.2 he'

theorem upper_chart {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ X)
    (hu : axis centerMark ∈ K) (hv : OuterBridge.lower centerMark ∈ K) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ Q : ℂ → ℂ,
      ContinuousOn Q K ∧ InjOn Q K ∧
        OuterBridge.plane N (Q (OuterBridge.lower centerMark)) =
          conj (OuterBridge.plane N (Q (axis centerMark))) ∧
      (∀ w ∈ K, ‖Q w‖ ≤ B ∧ picture N (Q w) = w^2) ∧
      ∀ t : ℂ, ‖t+1‖ ≤ 1/Real.pi → picture N t = -8/27 → t = Q (axis centerMark) := by
  obtain ⟨S,hs,hk',hi'⟩ := exists_compact_between hk open_X hi
  obtain ⟨n,h,hpos,hl,hb⟩ := ((transfers hs hi').and ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*(‖CuspMirror.cost 0‖ + 1)))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(1/Real.pi+1))))))).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hy := target_ready ((n:ℝ)/8) hk isOpen_interior (Y := unrotate)
    (fun _ _ => unrotate_analytic _) (fun w hw => by simpa [unrotate,turn_jet.2.1] using hk' hw)
  have hc : OuterBridge.lower centerMark = conj (axis centerMark) := by simp [OuterBridge.lower,axis]
  refine ⟨(n:ℝ)/8,by positivity,?_⟩
  filter_upwards [hy,eventually_ge_atTop (n+m),match_centers hu hv hi hc marks_sq.1
    (n := n) (by linarith),match_seed n] with N hN hN' hd hw
  obtain ⟨g,hg⟩ := hm (N-n) (by omega)
  have he : N = n+(N-n) := by omega
  have hh : PhaseTargets.Chart (CuspMirror.advance g n) (interior S) ((n:ℝ)/8) N := by
    exact he.symm ▸ advance_chart hg hpos
  obtain ⟨Q,hq⟩ := hh.realize hN.1
  refine ⟨Q,hq.continuous,hq.injective ?_,hd he hg hN.1 hq,?_,?_⟩
  · intro t _ x _ y _ hxy
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hxy
  · intro w hw
    refine ⟨hq.small w hw,?_⟩
    rw [picture,hq.orbit_eq _ hw,PhaseTargets.target,unrotate,mul_pow,← mul_assoc,squared_turn,one_mul]
  intro t ht hx
  have hr : ‖t‖ ≤ (n:ℝ)/2 := by
    have hu := norm_sub_norm_le t (-1)
    rw [norm_neg,norm_one,sub_neg_eq_add] at hu
    linarith
  exact determined he hg hN.1 hq hu hr (hw t ht hx)

end LeanLibrary.CenterHistory
