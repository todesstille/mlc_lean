module

public import LeanLibrary.ComplexDynamics.DividingGerm.Result

/-! Part I, §3. Joint physical charts for every prefix with signed block transitions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalDiskTower

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RotationTree LeanLibrary.BoundaryExtension LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter LeanLibrary.NeutralCycles
open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition LeanLibrary.NearParabolicFamily
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.LiftedFamily
open LeanLibrary.TwoWakeSides LeanLibrary.WakeBoundary LeanLibrary.MarkedWake
variable {G P : ℂ → ℂ} {ρ : ℝ} {a : ℂ}
open LeanLibrary.ComponentIntersections

open LeanLibrary.DividingGerm

open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
variable {C μ δ K : ℝ} {l n : ℕ} {m : ℤ} {L : List ℤ}
variable {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ}

theorem fraction_analytic (hv : Valid L) :
    AnalyticOnNhd ℂ (fractions L) (ball 0 1) := by
  induction L with
  | nil => exact fun _ _ => analyticAt_id
  | cons m L ih =>
    obtain ⟨hm,hL⟩ := valid_cons.mp hv
    intro z hz
    have hu := mem_ball_zero_iff.mp (maps hL hz)
    have hn : (m:ℂ)-fractions L z ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,norm_intCast] at hu
      linarith
    exact (analyticAt_const.sub (ih hL _ hz)).inv hn

/-- All signed digits of a block are allowed to vary. -/
structure Link (P Q : ℂ → ℂ) (w : List ℤ) (δ : ℝ) : Prop where
  inverse : ∃ b g, RotationInverse.Branch b g δ ∧
    Transition P Q (fractions w ∘ g) (ratio w) (targetR δ) ∧ Q = P ∘ (fractions w ∘ g)

theorem transition (e : RotationTree.Setup C l μ δ K)
    (hw : LargeList K (m::L)) (d : Model F Ω δ (P ∘ fractions (m::L))) :
    Transition P (gamma F δ (P ∘ fractions (m::L))) (BlockMap F δ (m::L))
      (ratio (m::L)) (targetR δ) := by
  have hp := target_pos d.angles.pos
  have hv := (small_first e.large hp e.fits hw).1
  obtain ⟨hm,_,he,_⟩ := inverse_data d.inverse
  have hx : MapsTo (chi F δ) (ball 0 (targetR δ)) (ball 0 1) :=
    fun _ hu => ball_subset_ball (by linarith [d.angles.small] : δ ≤ 1) (hm hu)
  exact ⟨(fraction_analytic hv).comp d.inverse.analytic hx,
    fun _ hu => fraction_range e.large hp e.fits hw (hx hu),
    by rw [BlockMap,comp_apply,he,BlockFraction.center],EventuallyEq.rfl⟩

theorem next_chart {V D : Set ℂ} {b : ℂ} {q : ℕ}
    (hn : Charted q n V δ P) (e : RotationTree.Setup C l μ δ K)
    (hw : LargeList K (m::L))
    (hs : RationalAttachments.Step q (ratio (m::L)).den V (ratio (m::L)) (D,b)) :
    ∃ Q, Charted (q*(ratio (m::L)).den) (n+1) D δ Q ∧
      Link P Q (m::L) δ := by
  obtain ⟨F,Ω,d⟩ := hn.append e hw
  obtain ⟨hv,hr⟩ := small_first e.large (target_pos d.angles.pos) e.fits hw
  obtain ⟨a,G,rfl,hg,hh⟩ := hn.node.physical
  obtain ⟨a₀,J,he,e',_,hj⟩ := aligned hn.node.period hg (order hv) hs
  have ha := exact_block hn.node.period hg e' hv hj hn.node.analytic hr hh d
  exact ⟨_,⟨⟨Nat.mul_pos hn.node.period (ratio _).den_pos,d.log_disk.analytic,
    d.log_disk.injective,a₀,J,he,e',ha⟩,extend_bounds e hn.bounds hw d,
    Or.inr ⟨F,Ω,_,d,rfl⟩⟩,⟨_,_,d.inverse,transition e hw d,rfl⟩⟩

end LeanLibrary.PhysicalDiskTower
