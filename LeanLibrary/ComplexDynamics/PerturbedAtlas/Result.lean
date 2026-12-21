module

public import LeanLibrary.ComplexDynamics.PerturbedAtlas.Splice

/-! Full marked atlas from a compact set of physical sections. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PerturbedAtlas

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

/-- The compact part of a marked return, including the full physical orbit. -/
structure CompactPart (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (U : ℂ → ℂ) (B H : ℝ)
    (n : ℕ) (E : Label → ℂ → ℂ) : Prop where
  patch : Patch h a s U B n (bounded s H) E
  overlap : Overlap h a s U H n E
  paths : ∀ i w, w ∈ bounded s H i →
    Travel (twist h (turn a)) V n (U (E i w)) (U w)

/-- The compact and unbounded parts are compatible in the *marked* petal. -/
structure Full (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (U : ℂ → ℂ) (B : ℝ)
    (n : ℕ) (E : Label → ℂ → ℂ) : Prop where
  sign : Sign s
  normal : NormalizedTransit.Normalized h a B U
  patch : Patch h a s U B n (cell s) E
  paths : ∀ i w, w ∈ cell s i →
    Travel (twist h (turn a)) V n (U (E i w)) (U w)

theorem travel_local (hi : Input h a) (hv : localDisk ⊆ V) (q : Trip h a n x y) (hy : y ≠ 0) :
    Travel (twist h (turn a)) V n x y := by
  refine ⟨q.last,fun k hk => ⟨hv (q.stays k hk),?_⟩⟩
  have hf : twist h (turn a) 0 = 0 := by rw [twist,mul_zero,(base_data hi.base).zero]
  intro hz
  change (twist h (turn a))^[k] x = 0 at hz
  apply hy
  rw [← q.last,← Nat.sub_add_cancel hk,iterate_add_apply,hz,iterate_fixed hf]

theorem create (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a) (win : HighTransit.Window a D r N n)
    (d : Transport h Z a t (projected h a W N) U N m B ε) (e : Room a t B r)
    (b : Band t r N n) (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (hB : 2 ≤ B)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hV : localDisk ⊆ V) (hs : Sign s) (du : NormalizedTransit.Normalized h a B U)
    (c : CompactPart h V a s U B (threshold D n K) l E) :
    let F := splice s (threshold D n K) E (PhysicalFlight.entry h a D W N l t)
    Full h V a s U B l F ∧ Tail h a D W N n t s (projection s F) := by
  have q := both_ends p hn hv win d e b hD hk hB hm ht
  have hH : 13 < threshold D n K := by
    unfold threshold cutoff
    linarith [norm_nonneg t,Nat.cast_nonneg (α := ℝ) n]
  have hl : 3 ≤ a⁻¹.re-5003*(r+l) := by
    linarith [win.budget,tolerance_pos,Nat.cast_nonneg (α := ℝ) l]
  have hi := p.control.input
  have ag := fun {i w} (hw : w ∈ cell s i) (hh : threshold D n K ≤ s.re*w.im) =>
    agree hi du hs hH c.patch q c.overlap hl hw hh
  refine ⟨⟨hs,du,combined hi du hs hH c.patch q c.overlap hl,?_⟩,
    projected_tail p hn win b hm ht hs (H := threshold D n K) ?_⟩
  · intro i w hw
    by_cases hc : s.re*w.im ≤ threshold D n K+1
    · have h' : w ∈ bounded s (threshold D n K) i := ⟨hw,hc⟩
      rw [bottom h']
      exact c.paths _ _ h'
    have hh : threshold D n K ≤ s.re*w.im := by linarith
    rw [ag hw hh]
    exact travel_local hi hV (q.orbit _ hw.1 (at_top hs hw hH hh).2)
      (du.avoids (show w ∈ band B from ⟨hw.1.1,hw.1.2.trans hB⟩)).1
  · intro w hw hh
    have hc : w ∈ cell s .a := ⟨hw,by linarith,Or.inr rfl⟩
    rw [projection,ag hc hh]

theorem Full.atlas (f : Full h V a s U B l E) : Atlas s (projection s E) :=
  f.patch.atlas f.normal f.sign

theorem Full.resolve (f : Full h V a s U B l E)
    {φ : ℂ → ℂ} (hφ : Rotated s b (projection s E) φ)
    (hx : turn (-b) * x ∈ φ '' collar) (hz : x ≠ 0) :
    ∃ i : Label, ∃ w ∈ cell s i, panel s i w ∈ collar ∧ E i w ∈ innerBand B ∧
      x = criticalValue * cylinder s (E i w) ∧
      twist (restriction φ) (turn (-b)) x = criticalValue * cylinder s w ∧
      Travel (twist h (turn a)) V l (U (E i w)) (U w) := by
  obtain ⟨i,w,hw,hc,he,hr⟩ := hφ.lift_all hx hz
  exact ⟨i,w,hw,hc,f.patch.range _ _ hw,he.symm,hr,f.paths _ _ hw⟩

theorem Full.rotation (f : Full h V a s U B l E)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (b : Band t r N n) (ha : 0 < a.re)
    (L : Tail h a D W N n t s (projection s E)) :
    Rotated s (if s = 1 then a⁻¹ else (beta h a)⁻¹)
      (projection s E) (ParabolicReturn.chart s (projection s E)) := by
  refine rotated f.atlas (L.positive p hn win b f.sign) ?_
  rcases f.sign with rfl|rfl
  · simpa using EndMultiplier.upper L f.atlas ha p hn win b
  · simpa [show (-1:ℂ) ≠ 1 by norm_num] using EndMultiplier.lower L f.atlas ha p hn win b

end LeanLibrary.PerturbedAtlas
