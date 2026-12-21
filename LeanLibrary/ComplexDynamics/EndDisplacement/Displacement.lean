module

public import LeanLibrary.ComplexDynamics.EndDisplacement.Equation

/-! Full limiting shift for the unprojected high bridge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndDisplacement

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.EndSlope
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {d U : ℕ → ℂ}

theorem displacement (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : Window a D r N n) (e : AtEnd h a d s b)
    (hu : Tendsto U atTop (𝓝 w)) (hw : w ∈ wide N)
    (he : ∀ᶠ j in atTop, eligible D r N n (U j + d j)) :
    Tendsto (fun j => start h a D W N n (U j+d j) - (U j+d j) + n) atTop (𝓝 (a⁻¹/b)) := by
  let V (j : ℕ) := start h a D W N n (U j+d j) - d j
  have ht : ∀ᶠ j in atTop, Bridge h a D W N n (U j+d j) (V j+d j) ∧
      0 ≤ (V j).re ∧ (V j).re ≤ N ∧ V j ∈ closedBall (w+a⁻¹) (230*r+1) := by
    filter_upwards [he,hu.eventually (ball_mem_nhds w one_pos)] with j hj hv
    obtain ⟨hb,hl,hr,hd⟩ := high_start p hn win hj
    refine ⟨by simpa only [V,sub_add_cancel] using hb,?_,?_,?_⟩
    · unfold V;rw [sub_re,e.vertical];linarith [win.room,win.budget,tolerance_pos]
    · unfold V;rw [sub_re,e.vertical];linarith [win.deficit]
    rw [mem_closedBall,dist_eq_norm]
    have hh := norm_add_le (start h a D W N n (U j+d j) - (U j+d j+a⁻¹)) (U j-w)
    rw [show start h a D W N n (U j+d j) - (U j+d j+a⁻¹) + (U j-w) =
      V j - (w+a⁻¹) by unfold V;ring] at hh
    rw [dist_eq_norm] at hv
    linarith
  apply sublimit
  intro σ hσ
  obtain ⟨z,_,τ,hτ,hv⟩ := (isCompact_closedBall (w+a⁻¹) (230*r+1)).tendsto_subseq'
    (x := V ∘ σ) ((hσ.tendsto_atTop.eventually ht).mono (fun _ hx => hx.2.2.2)).frequently
  let l := σ ∘ τ
  have hl : StrictMono l := hσ.comp hτ
  have hz : z ∈ wide N := by
    have hh : Tendsto (fun j => (V (l j)).re) atTop (𝓝 z.re) :=
      continuous_re.continuousAt.tendsto.comp hv
    have h₀ : 0 ≤ z.re := ge_of_tendsto hh ((hl.tendsto_atTop.eventually ht).mono fun _ h => h.2.1)
    have h₁ : z.re ≤ N := le_of_tendsto hh ((hl.tendsto_atTop.eventually ht).mono fun _ h => h.2.2.1)
    exact ⟨by linarith,by linarith⟩
  have hU := hu.comp hl.tendsto_atTop
  have hV : Tendsto (V ∘ l) atTop (𝓝 z) := hv
  have h := limit_equation (n := n) p hn (e.subseq hl) hU hw hV hz
    ((hl.tendsto_atTop.eventually ht).mono fun _ h => h.1)
  refine ⟨τ,hτ,?_⟩
  rw [← h]
  apply ((hV.sub hU).add_const (n:ℂ)).congr'
  filter_upwards with j
  simp only [V,l,comp_apply]
  ring

end LeanLibrary.EndDisplacement
