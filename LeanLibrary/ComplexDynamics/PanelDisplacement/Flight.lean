module

public import LeanLibrary.ComplexDynamics.PanelDisplacement.Clock

/-! PanelDisplacement — Flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelDisplacement

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}

theorem ordered (hs : Sign s) (hc : cylinder s z = cylinder s v) (hle : z.re ≤ v.re) :
    ∃ n : ℕ, z + n = v := by
  rcases (AlignedReturn.cylinder_eq hs).mp hc with ⟨n,hn⟩|⟨n,hn⟩
  · exact ⟨n,eq_sub_iff_add_eq.mp hn⟩
  have he := congrArg Complex.re hn
  rw [sub_re,natCast_re] at he
  have hn' : (n : ℝ) ≤ 0 := by linarith
  have he' : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn')
  exact ⟨0,by simpa [he'] using hn.symm⟩

theorem travel_band (d : NormalizedTransit.Normalized h a B U)
    (hv : MapsTo U (band B) V) (hz : z ∈ band B) (hy : y ∈ band B) (he : z+n = y) :
    Travel (twist h (turn a)) V n (U z) (U y) := by
  subst y
  have hu : z.re + (n:ℝ) ≤ B := by simpa only [add_re,natCast_re] using hy.2
  refine ⟨PerturbedAtlas.iterate d hz hu,?_⟩
  intro k hk
  have ht := (add_le_add_right (show (k : ℝ) ≤ n by exact_mod_cast hk) z.re).trans hu
  rw [PerturbedAtlas.iterate d hz ht]
  have hb : z+k ∈ band B := by
    change 1 ≤ (z+k).re ∧ (z+k).re ≤ B
    constructor <;> rw [add_re,natCast_re]
    · exact hz.1.trans (le_add_of_nonneg_right (by positivity))
    · exact ht
  exact ⟨hv hb,(d.avoids hb).1⟩

theorem within_source {S₀ : Set ℂ} (d : NormalizedTransit.Normalized h a B U)
    (hh : CriticalInverse.Based h S₀) :
    MapsTo U (band B) (PetalExtension.source S₀ a) := by
  intro z hz
  apply hh.contains
  rw [mem_ball,dist_zero_right]
  exact (d.small z hz).trans_lt (by norm_num)

/-- A cut before the marked flight and a cut after it suffice. -/
def straddles (s : ℂ) (B : ℝ) (E : Label → ℂ → ℂ) (z v : ℂ) : Prop :=
  z ∈ band B ∧ v ∈ band B ∧ 2 ≤ v.re ∧
  ∀ i w, w ∈ cell s i → cylinder s z = cylinder s (E i w) → z.re ≤ (E i w).re

theorem central (p : Full h V a s U B l E) (hz : z ∈ band B)
    (hv : v ∈ band B) (h₁ : z.re ≤ 3) (h₂ : 2 ≤ v.re) : straddles s B E z v :=
  ⟨hz,hv,h₂,fun i w hw _ => h₁.trans (p.patch.range i w hw).1⟩

theorem physical (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (hv : MapsTo U (band B) V) (ht : transition s b φ z v)
    (hs : straddles s B E z v) (hn : elapsed s b l E φ z v = n) :
    Travel (twist h (turn a)) V n (U z) (U v) := by
  obtain ⟨i,w,hw,hz,hv',he⟩ := resolve_lift p d ht
  obtain ⟨j,hj⟩ := ordered p.sign hz (hs.2.2.2 i w hw hz)
  obtain ⟨m,hm⟩ := ordered p.sign hv' (hw.1.2.trans hs.2.2.1)
  have he' : (n : ℂ) = ((j+l+m:ℕ) : ℂ) := by
    rw [← hn,he,← hj,← hm]
    push_cast
    ring
  have hn' : n = j+l+m := by exact_mod_cast he'
  have hb := inside (p.patch.range _ _ hw)
  have hw' : w ∈ band B := ⟨hw.1.1,(hw.1.2.trans hs.2.2.1).trans hs.2.1.2⟩
  rw [hn']
  exact CylinderGerm.travel_add
    (CylinderGerm.travel_add (travel_band p.normal hv hs.1 hb hj) (p.paths _ _ hw))
    (travel_band p.normal hv hw' hs.2.1 hm)

end LeanLibrary.PanelDisplacement
