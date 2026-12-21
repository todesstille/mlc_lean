module

public import LeanLibrary.ComplexDynamics.MarkedAtlas.Frame

/-! Keep the same high formula through subsequence extraction and increasing depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {Y : ℕ → ℂ → ℂ} {b₀ : ℕ → ℝ}

/-- Once the parabolic limit is fixed, a single depth works eventually. -/
private theorem along_limit (hf : Based f S) (hs : Sign s) (hH : 10^13 ≤ H)
    (ha : Tendsto α atTop (𝓝 0)) (ht : Tendsto (fun i => (α i)⁻¹.re) atTop atTop)
    (hb : Tendsto b₀ atTop atTop)
    (b : Family f S criticalValue (fun i => twist (g i) (turn (α i))) M T)
    (h₀ : ∀ i, g i 0 = 0)
    (h₁ : ∀ i, Ready (g i) (T i) (α i) (Y i) (b₀ i) r n H) :
    ∃ l : ℕ, n ≤ l ∧ 10*r ≤ (l:ℝ) ∧
      ∀ᶠ i in atTop, Marked (g i) (T i) (α i) s (Y i) (b₀ i) r n H l := by
  obtain ⟨A,j,g',G,J,d⟩ := SheetVertex.charts hf
  have hz : Reference f (physical j) :=
    ⟨d.physical_map,fun _ hw => physical_safe hf.base d.tilted d.chart hw⟩
  have hu := Eventually.of_forall (f := atTop) fun i => (h₁ i).data.2.1
  have u := PetalLimit.from_normalized hf hz hb b
    (Eventually.of_forall fun i => (h₁ i).data.1) hu
  have hd : ∀ᶠ k : ℕ in atTop, n ≤ depth k ∧ 10*r ≤ (depth k:ℝ) := by
    filter_upwards [eventually_ge_atTop n,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10*r))] with k hk hkr
    unfold depth
    exact ⟨by omega,by push_cast;linarith⟩
  obtain ⟨k,dk,hk,hr⟩ := ((CompactDiagram.diagrams d hs H).and hd).exists
  have ho := HighOverlap.overlap d hs hH k
  have hbig := ht.eventually (eventually_ge_atTop (10000*(r+depth k)))
  have hm := SourceMotion.moving_map b (hf.contains (mem_ball_self (by norm_num)))
  have loc := located_reentry hf.base ha hm (hbig.mono fun i hi => (h₁ i).prepare hr hi)
  have hc := finite_part dk ho u b hu (Eventually.of_forall h₀) loc
  refine ⟨depth k,hk,hr,?_⟩
  filter_upwards [hc,hbig] with i hi ht'
  obtain ⟨E,hc,he⟩ := hi
  exact finish hH hs hk hr ht' hc he

/-- The depths can even be prescribed arbitrarily far out, provided the angle and
width meet the corresponding conditions. No prescribed convergence rate for the
perturbation of the base map is required. -/
private theorem simultaneous (r : ℝ) (n : ℕ) (hH : 10^13 ≤ H) :
    ∀ᶠ l : ℕ in atTop, ∀ h S a U B, Based h S → ‖a‖ ≤ 1/((l:ℝ)+1) →
      11000*(l:ℝ)+4 ≤ a⁻¹.re → (l:ℝ) ≤ B →
      Ready h (source S a) a U B r n H →
      ∀ s, Sign s → Marked h (source S a) a s U B r n H l := by
  by_contra hn
  obtain ⟨d,hd,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose h V a U B hb ha ht hw hr s hs hno using hbad
  have hd' : Tendsto (fun i => (d i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop
  have ha' : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd.tendsto_atTop)
      (fun i => norm_nonneg _) ha
  have ht' : Tendsto (fun i => (a i)⁻¹.re) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith [ht i,Nat.cast_nonneg (α := ℝ) (d i)]) hd'
  have hw' := tendsto_atTop_mono hw hd'
  obtain ⟨j,f,S,M,hj,hf,b⟩ := BaseLimit.subsequence ha' hb
  have aux {x : ℂ} (hx : Sign x) :=
    along_limit hf hx hH (ha'.comp hj.tendsto_atTop) (ht'.comp hj.tendsto_atTop)
      (hw'.comp hj.tendsto_atTop) b (fun i => (base_data (hb (j i)).base).zero)
      (fun i => hr (j i))
  obtain ⟨l₁,_,_,hp⟩ := aux (show Sign 1 from Or.inl rfl)
  obtain ⟨l₂,_,_,hm⟩ := aux (show Sign (-1) from Or.inr rfl)
  obtain ⟨i,hi,hi',hl⟩ := (hp.and (hm.and
    ((hd.comp hj).tendsto_atTop.eventually (eventually_ge_atTop (max l₁ l₂))))).exists
  apply hno (j i)
  rcases hs (j i) with e|e <;> rw [e]
  · exact hi.extend (hb _) (le_trans (le_max_left ..) hl) (ht _)
  · exact hi'.extend (hb _) (le_trans (le_max_right ..) hl) (ht _)

/-- Once a depth is chosen, one angle radius works independently of the strip,
of the reference chart, and of the choice of normalized transport. -/
theorem uniform (r : ℝ) (n : ℕ) (hH : 10^13 ≤ H) :
    ∀ᶠ l : ℕ in atTop, ∃ δ > 0, ∀ h S a U B, Based h S → a ∈ ball (0:ℂ) δ →
      a ≠ 0 → |a.im| ≤ a.re → (l:ℝ) ≤ B → Ready h (source S a) a U B r n H →
      ∀ s, Sign s → Marked h (source S a) a s U B r n H l := by
  obtain ⟨_,_,_,_,_,_,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  filter_upwards [simultaneous r n hH] with l hl
  obtain ⟨δ,hδ,_,hp⟩ := q.radius (11000*l+4)
  refine ⟨min δ (1/((l:ℝ)+1)),by positivity,?_⟩
  intro h S a U B hb ha hn hw
  obtain ⟨hu,hd⟩ := lt_min_iff.mp (mem_ball.mp ha)
  exact hl _ _ _ _ _ hb (by simpa using hd.le) (hp _ (mem_ball.mpr hu) hn hw).2.2

end LeanLibrary.MarkedAtlas
