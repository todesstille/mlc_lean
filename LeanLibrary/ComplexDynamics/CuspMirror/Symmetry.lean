module

public import LeanLibrary.ComplexDynamics.CuspMirror.Choice

/-! CuspMirror — Symmetry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem match_centers
    (hu : u ∈ K) (hv : v ∈ K)
    (hi : K ⊆ X) (hc : v = conj u) (hx : u^2 = -8/27)
    (hn : ‖cost 0‖ + 1 < (n:ℝ)/4) :
    ∀ᶠ N : ℕ in atTop, ∀ {m g S Q}, N = n+m → Transfer S n m g →
    Admissible (PhaseTargets.target unrotate N) K (interior S) ((n:ℝ)/8) →
    Realizes (advance g n) (PhaseTargets.target unrotate N) K ((n:ℝ)/8) N Q →
    OuterBridge.plane N (Q v) = conj (OuterBridge.plane N (Q u)) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (seed_reflect (hi hu) (hi hv) hc hx n)
  filter_upwards [reflect_phase ((n:ℝ)/8),angle_small ((n:ℝ)/8) hr] with N hf ha
  intro m g S Q he hg hy hq
  have hb := hq.small _ hu
  obtain ⟨hp,t,ht,hb'⟩ := hf _ hb
  have hs := h (ha _ (mem_closedBall_zero_iff.mpr hb)).1
  have ht' : ‖t‖ ≤ (n:ℝ)/2 := by
    linarith [norm_le_norm_sub_add t (conj (Q u)),Complex.norm_conj (Q u),norm_nonneg (Q u)]
  have he' : (quadraticMap (OuterBridge.plane N t))^[m+1] 0 = seed n v (angle N t) := by
    rw [OuterBridge.plane,ht,hp,hs,conjugate_orbit,original he hg hy hq hu]
  rw [← determined he hg hy hq hv ht' he',OuterBridge.plane,ht,hp]

theorem symmetric (hk : IsCompact K) (hi : K ⊆ X)
    (hu : u ∈ K) (hv : v ∈ K) (hc : v = conj u) (hx : u^2 = -8/27) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ Q : ℂ → ℂ,
      ContinuousOn Q K ∧ InjOn Q K ∧
        OuterBridge.plane N (Q v) = conj (OuterBridge.plane N (Q u)) ∧
      ∀ w ∈ K, ‖Q w‖ ≤ B ∧
        turn (angle N (Q w)) * orbit Qzero (angle N (Q w)) N = w^2 := by
  obtain ⟨S,hs,hk',hi'⟩ := exists_compact_between hk open_X hi
  obtain ⟨n,h,hpos,hl⟩ := ((transfers hs hi').and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*(‖cost 0‖ + 1)))))).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hy := target_ready ((n:ℝ)/8) hk isOpen_interior (Y := unrotate)
    (fun _ _ => unrotate_analytic _) (fun w hw => by simpa [unrotate,turn_jet.2.1] using hk' hw)
  refine ⟨(n:ℝ)/8,by positivity,?_⟩
  filter_upwards [hy,eventually_ge_atTop (n+m),match_centers hu hv hi hc hx
    (n := n) (by linarith)] with N hN hN' hd
  obtain ⟨g,hg⟩ := hm (N-n) (by omega)
  have he : N = n+(N-n) := by omega
  have hh : PhaseTargets.Chart (advance g n) (interior S) ((n:ℝ)/8) N := by
    exact he.symm ▸ advance_chart hg hpos
  obtain ⟨Q,hq⟩ := hh.realize hN.1
  refine ⟨Q,hq.continuous,hq.injective ?_,hd he hg hN.1 hq,?_⟩
  · intro t _ x _ y _ hxy
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hxy
  intro w hw
  refine ⟨hq.small w hw,?_⟩
  rw [hq.orbit_eq _ hw,PhaseTargets.target,unrotate,mul_pow,← mul_assoc,squared_turn,one_mul]

end LeanLibrary.CuspMirror
