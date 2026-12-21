module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Patch

/-! ShrinkingAccess — Continue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess
variable {G : ℕ → ℂ → ℂ} {c : ℂ}

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  {p : X → ℂ} {W : ℕ → X → ℂ} {i j : X} {d : ℕ → ℕ}

/-- For a family of finite escapes the whole lift follows every cluster value. -/
theorem shrinking_family (hp : Continuous p) (hu : ∀ b, p b ∉ post)
    (hw : ∀ n, Continuous (W n)) (he : ∀ n b, full^[d n] (W n b) = p b)
    (hd : ∀ n, 0 < d n) (hd' : Tendsto d atTop atTop)
    (hb : ∀ n b, ‖W n b‖ < wall)
    (hf : ∀ b, terminates (p b)) (ht : Tendsto (fun n => W n i) atTop (𝓝 c)) :
    TendstoLocallyUniformlyOn W (fun _ => c) atTop univ := by
  let Q := fun a => Tendsto (fun n => W n a) atTop (𝓝 c)
  have hl (a : X) : ∃ A : Set X, IsOpen A ∧ a ∈ A ∧
      ∀ b ∈ A, Q b → TendstoUniformlyOn W (fun _ => c) atTop A := by
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp post_compact.isClosed.isOpen_compl (p a) (hu a)
    let B := p ⁻¹' ball (p a) (r/2)
    have ho : IsOpen B := isOpen_ball.preimage hp
    have ha : a ∈ B := mem_ball_self (by positivity)
    refine ⟨connectedComponentIn B a,ho.connectedComponentIn,mem_connectedComponentIn ha,
      fun b hbi h => shrinking_patch isPreconnected_connectedComponentIn hp.continuousOn hr hs ?_
        (fun n => (hw n).continuousOn) (fun n c _ => he n c) hd hd' (fun n b _ => hb n b) (fun b _ => hf b) hbi h⟩
    exact fun _ h => ball_subset_closedBall (connectedComponentIn_subset B a h)
  have heq (a : X) (_ : a ∈ (univ : Set X)) :
      ∀ᶠ b in 𝓝[univ] a, Q a ↔ Q b := by
    obtain ⟨A,ho,ha,hA⟩ := hl a
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha)] with b hb
    exact ⟨fun h => (hA a ha h).tendsto_at hb,fun h => (hA b hb h).tendsto_at ha⟩
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε a _
  have h : Q i ↔ Q a := isPreconnected_univ.induction₂ (fun x y => Q x ↔ Q y)
    heq (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ i) (mem_univ a)
  obtain ⟨A,ho,ha,hA⟩ := hl a
  exact ⟨A,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha),
    Metric.tendstoUniformlyOn_iff.mp (hA a ha (h.mp ht)) ε hε⟩

end LeanLibrary.ShrinkingAccess
