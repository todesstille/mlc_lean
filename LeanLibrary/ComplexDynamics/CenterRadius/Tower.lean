module

public import LeanLibrary.ComplexDynamics.CenterRadius.Interior

/-! CenterRadius — Tower. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterRadius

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

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

/-- A ball in the lift at every height, with a single absolute constant. -/
theorem tower_radius :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ c > (0:ℝ), ∀ {ang mH roots}, FromMain ang (mH,roots) →
    ∀ n : ℕ, (∀ i ≤ n, Written K (ang i)) →
      let p := chainPeriod ang (n+1)
      ∃ x g, param x = roots n ∧ Inside p (mH (n+1)) x g ∧
        ∀ a : ℂ, 2^(n+1) * (‖a-g 0‖*(p:ℝ)^2) < c → param a ∈ mH (n+1) := by
  obtain ⟨R,hR,K,hK,hh⟩ := rotation_charts
  obtain ⟨c,hc,he⟩ := inradius hR
  refine ⟨K,hK,c,hc,?_⟩
  intro ang mH roots h n hw p
  obtain ⟨P,d,hd,hr,_⟩ := hh h (n+1) (fun i hi => hw i (Nat.le_of_lt_succ hi))
  have ht := h.2.attaches n
  change RationalAttachments.Step _ _ (mH n) _ (mH (n+1),roots n) at ht
  rw [← hr n rfl] at ht
  obtain ⟨g,hg,hp,_⟩ := extend_cap (period_positive h n) (h.2.large n) ht d hR
  refine ⟨_,g,hr n rfl,hg,?_⟩
  intro a ha
  obtain ⟨w,hw,rfl⟩ := he hg hd hp a ha
  exact (hg.physical _ hw).1

theorem primary_radius :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ c > (0:ℝ), ∀ {θ D b}, Written K θ →
    RationalAttachments.Step 1 θ.den mainCardioid θ (D,b) →
    ∃ g, param θ = b ∧ Inside θ.den D θ g ∧
      ∀ a : ℂ, ‖a-g 0‖*(θ.den:ℝ)^2 < c → param a ∈ D := by
  obtain ⟨C,_,hh⟩ := setup
  obtain ⟨l,hl⟩ := hh.exists
  obtain ⟨r,K,d⟩ := hl 3
  have hr := target_pos d.regime.1.pos
  obtain ⟨c,hc,he⟩ := inradius hr
  refine ⟨K,d.large,c/2,by positivity,?_⟩
  intro θ D b hw ht
  obtain ⟨Q,hq,hb,h₀⟩ := (base_chart r).child d hw ht
  rw [← hb] at ht
  have hn : 1 < θ.den := by
    obtain ⟨m,L,hL,rfl⟩ := hw
    exact BlockFraction.order (fun _ hx => d.large.trans (hL _ hx).le)
  obtain ⟨g,hg,hp,_⟩ := extend_cap Nat.one_pos hn ht hq.node hr
  have hi := he hg hq.bounds hp
  simp only [one_mul,zero_add,pow_one,h₀,id_eq] at hg hi hb
  refine ⟨g,hb,hg,?_⟩
  intro a ha
  obtain ⟨w,hw,rfl⟩ := hi a (by linarith)
  exact (hg.physical _ hw).1

end LeanLibrary.CenterRadius
