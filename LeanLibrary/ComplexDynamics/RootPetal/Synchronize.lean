module

public import LeanLibrary.ComplexDynamics.RootPetal.Gate

/-! RootPetal — Synchronize. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RootPetal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

variable {m k : ℕ} (d : Data n l C δ Y G)
include d

theorem Data.agree (hm : ready n l m C δ Y u z) (hk : ready n l k C δ Y u z)
    (ht : m ≤ k) (hr : (clock n m C δ Y u z).re + k ≤ n-C) :
    clock n m C δ Y u z = clock n k C δ Y u z := by
  obtain ⟨v,hv,_,he⟩ := hm
  obtain ⟨w,hw,_,hf⟩ := hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [d.value hv he,Nat.cast_add] at hr
  rw [sub_re,natCast_re] at hr
  have hb := (d.width_bound hv.1).1
  have hs : v+i ∈ LeanLibrary.OrbitComparison.band (width n C u+1) :=
    ⟨by change 1 ≤ (v+i).re;rw [add_re,natCast_re]
        linarith [hv.2.1,Nat.cast_nonneg (α := ℝ) i],
      by rw [add_re,natCast_re];linarith⟩
  have hh := walk (d.panel hv.1)
    (show v ∈ LeanLibrary.OrbitComparison.band (width n C u+1) from
      ⟨hv.2.1.le,by linarith [hv.2.2]⟩) (n := i) (by linarith)
  change advance n i u (row n Y u v) = row n Y u (v+i) at hh
  have ha : row n Y u (v+i) = row n Y u w := by
    rw [← hh,he,hf,advance,advance,advance,Nat.add_comm m,iterate_add_apply]
  have hw' : w ∈ LeanLibrary.OrbitComparison.band (width n C u+1) :=
    ⟨hw.2.1.le,by linarith [hw.2.2]⟩
  have hg := section_inj (d.panel hv.1) hs hw' ha
  rw [d.value hv he,d.value hw hf,← hg,Nat.cast_add];abel

theorem Data.realizes (hz : ready n l m C δ Y u z) (hw : ready n l k C δ Y u w)
    (hr : printMark n m C δ Y u z ∈ ball (0:ℂ) (3/2))
    (he : horn G u (printMark n m C δ Y u z) = printMark n k C δ Y u w) :
    ∃ i j : ℕ, width n C u - 1 < (clock n m C δ Y u z).re+i-
        ((clock n k C δ Y u w).re+j) ∧
      (clock n m C δ Y u z).re+i-((clock n k C δ Y u w).re+j) ≤ width n C u+l ∧
      (quadraticMap (plane n u))^[i] z = (quadraticMap (plane n u))^[j] w := by
  have hu : u ∈ ball (-1:ℂ) δ := by obtain ⟨_,h,_⟩ := hz;exact h.1
  apply compare_read (d.panel hu) (d.read hz) (d.read hw)
  · rw [multiplier_eq];exact d.domain hu hr
  · rw [multiplier_eq];exact he

end LeanLibrary.RootPetal
