module

public import LeanLibrary.ComplexDynamics.OutgoingTrace.System

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutgoingTrace — Values. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingTrace
open LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

variable {m : ℕ} {A : Set ℂ} {Y : ℕ → ℂ → ℂ} {S T : ℂ → ℂ}

theorem System.right_room (d : System F Y G U h A C H K m) (hw : w ∈ sectionAt H)
    (ht : ‖t-w‖ ≤ limitError K H w) (hn : m ≤ n) : t-n ∈ outlet C := by
  have he : limitError K H w ≤ K := by
    apply mul_le_of_le_one_right d.bound
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sub_nonneg.mpr hw.2.2.le)
  have hc := (abs_re_le_norm _).trans (ht.trans he)
  rw [sub_re] at hc
  change (t-(n:ℂ)).re < C
  rw [sub_re,natCast_re]
  linarith [hw.2.1,d.room,(abs_le.mp hc).2,Nat.cast_le (α := ℝ) |>.mpr hn]

theorem System.values (d : System F Y G U h A C H K m) (b : Limit F f C)
    (hw : w ∈ sectionAt H) :
    ∃ t : ℂ, ‖t-w‖ ≤ limitError K H w ∧
      ∀ n : ℕ, m ≤ n → follows h A n (f (t-n)) (U w) := by
  obtain ⟨v,hv,he⟩ := d.entries w hw
  obtain ⟨t,ht,s,hs,hq⟩ := (isCompact_closedBall w (limitError K H w)).tendsto_subseq'
    (x := v) (hv.mono (fun _ hz => mem_closedBall_iff_norm.mpr hz)).frequently
  have ht' := mem_closedBall_iff_norm.mp ht
  refine ⟨t,ht',fun n hn => ?_⟩
  have h₀ := d.subseq hs.tendsto_atTop
  exact limit_follows h₀.closed h₀.physical (hs.tendsto_atTop.eventually (he n hn))
    ((b.joint _ (d.right_room hw ht' hn)).eval hs.tendsto_atTop (hq.sub_const (n:ℂ)))
    (h₀.incoming w hw)

theorem System.chart (d : System F Y G U h A C H K m) (b : Limit F f C)
    (hd : dichotomy f (outlet C)) : Chart f C := by
  refine ⟨b.regular,hd.resolve_right ?_⟩
  rintro ⟨v,hv⟩
  have hh {w : ℂ} (hw : w ∈ sectionAt H) : h^[m] v = U w := by
    obtain ⟨t,ht,he⟩ := d.values b hw
    have hu := (he m le_rfl).1
    rwa [hv _ (d.right_room hw ht le_rfl)] at hu
  have he := d.marks (on_ray H 0) (on_ray H 1)
    ((hh (on_ray H 0)).symm.trans (hh (on_ray H 1)))
  have hc := congrArg Complex.im he
  simp [ray] at hc

theorem System.trace (d : System F Y G U h A C H K m) (b : Limit F f C)
    (hd : dichotomy f (outlet C)) : ∃ S, Trace f U h A C H K m S := by
  choose! S hS he using fun w hw => d.values b (w := w) hw
  exact ⟨S,d.chart b hd,hS,he⟩

end LeanLibrary.OutgoingTrace
