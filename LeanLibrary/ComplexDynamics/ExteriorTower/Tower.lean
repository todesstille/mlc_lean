module

public import LeanLibrary.ComplexDynamics.ExteriorTower.History

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Result

/-! ExteriorTower — Tower. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorTower

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

open LeanLibrary.LocalExteriorLift
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition
open LeanLibrary.PhysicalDiskTower LeanLibrary.HyperbolicComponents
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteCrossing
variable {W : List (ℂ × ℤ)} {T : List ℤ} {ang : ℕ → ℚ} {mH : ℕ → Set ℂ}
variable {roots : ℕ → ℂ} {words : ℕ → List ℤ} {Q : ℂ → ℂ} {i j : ℕ}
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency LeanLibrary.CardioidPortrait

theorem linked {c : ℂ} {k : ℕ} (b : Settings d L R Y l μ C δ r K)
    (e : Charted k n V r Q) (h : Presented R Y r K words n Q)
    (hw : words n = m::T) (ht : LargeList K (m::T))
    (hs : RationalAttachments.Step k (ratio (m::T)).den V (ratio (m::T)) (S,c)) :
    ∃ B, Charted (k*(ratio (m::T)).den) (n+1) S r B ∧
      Link Q B (m::T) r ∧ Presented R Y r K words (n+1) B := by
  obtain ⟨G,Γ,D',g⟩ := append_word h ht hw
  have f := (g.control b).model
  obtain ⟨hv,hr⟩ := small_first b.large (target_pos f.angles.pos) b.room ht
  obtain ⟨a,H,rfl,hg,hh⟩ := e.node.physical
  obtain ⟨a₀,J,he,e',_,hj⟩ := aligned e.node.period hg (order hv) hs
  have ha := exact_block e.node.period hg e' hv hj e.node.analytic hr hh f
  refine ⟨_,⟨⟨Nat.mul_pos e.node.period (ratio _).den_pos,f.log_disk.analytic,
    f.log_disk.injective,a₀,J,he,e',ha⟩,extend_bounds b.operates e.bounds ht f,
    Or.inr ⟨G,Γ,_,f,rfl⟩⟩,⟨_,_,f.inverse,transition b.operates ht f,rfl⟩,?_⟩
  rw [Presented,ite_eq_right (Nat.succ_ne_zero _)]
  exact ⟨_,_,_,_,g,rfl⟩

theorem tower (b : Settings d L R Y l μ C δ r K)
    (h : FromMain ang (mH,roots)) (hw : Blocks K ang words n) :
    ∃ U, Tower mH ang words U r n ∧ ∀ i ≤ n, Presented R Y r K words i (U i) := by
  induction n with
  | zero =>
    refine ⟨fun _ => id,⟨rfl,?_,fun i hi => (by omega)⟩,?_⟩
    · intro i hi
      rw [show i = 0 by omega,show mH 0 = mainCardioid from h.1]
      exact base_chart r
    intro i hi
    simp [Presented,show i = 0 by omega]
  | succ n ih =>
    obtain ⟨U,hu,hp⟩ := ih (hw.restrict (Nat.le_succ _))
    have step : ∃ B, Charted (chainPeriod ang (n+1)) (n+1) (mH (n+1)) r B ∧
        Link (U n) B (words n) r ∧ Presented R Y r K words (n+1) B := by
      obtain ⟨hne,hl,he⟩ := hw n (Nat.lt_succ_self _)
      have hs : RationalAttachments.Step (chainPeriod ang n) (ang n).den (mH n)
          (ang n) (mH (n+1),roots n) := h.2.attaches n
      rw [chainPeriod,← he]
      rw [← he] at hs
      cases ht : words n with
      | nil => exact (hne ht).elim
      | cons m T =>
        rw [ht] at hs hl
        exact linked b (hu.charts _ le_rfl) (hp _ le_rfl) ht hl hs
    obtain ⟨B,hq,hL,hB⟩ := step
    refine ⟨Function.update U (n+1) B,⟨by simp [hu.first],?_,?_⟩,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|hlt
      · simpa only [update_self] using hq
      rw [update_of_ne hlt.ne]
      exact hu.charts _ (by omega)
    · intro i hi
      rw [update_of_ne hi.ne]
      rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
      · rw [update_self];exact hL
      rw [update_of_ne (by omega : i+1 ≠ n+1)]
      exact hu.next i hlt
    intro i hi
    rcases hi.eq_or_lt with rfl|hlt
    · simpa only [update_self] using hB
    rw [update_of_ne hlt.ne]
    exact hp _ (by omega)

end LeanLibrary.ExteriorTower
