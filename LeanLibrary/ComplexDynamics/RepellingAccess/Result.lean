module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Patch

/-! RepellingAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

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

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  {p : X → ℂ} {W : ℕ → X → ℂ} {i j : X} {d : ℕ → ℕ}

/-- Only one point of an arbitrary continuous family of lifts has to be tracked. -/
theorem continuation (hp : Continuous p) (hu : ∀ b, p b ∉ post)
    (hw : ∀ n, Continuous (W n)) (he : ∀ n b, full^[d n] (W n b) = p b)
    (hd : ∀ n, 0 < d n) (ht : Tendsto (fun n => W n i) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn W (fun _ => 0) atTop univ := by
  let Q := fun a => Tendsto (fun n => W n a) atTop (𝓝 0)
  have hl (a : X) : ∃ A : Set X, IsOpen A ∧ a ∈ A ∧
      ∀ b ∈ A, Q b → TendstoUniformlyOn W (fun _ => 0) atTop A := by
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp post_compact.isClosed.isOpen_compl (p a) (hu a)
    let B := p ⁻¹' ball (p a) (r/2)
    have ho : IsOpen B := isOpen_ball.preimage hp
    have ha : a ∈ B := mem_ball_self (by positivity)
    refine ⟨connectedComponentIn B a,ho.connectedComponentIn,mem_connectedComponentIn ha,
      fun b hb h => patch isPreconnected_connectedComponentIn hp.continuousOn hr hs ?_
        (fun n => (hw n).continuousOn) (fun n c _ => he n c) hd hb h⟩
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

theorem Access.whole_family (P : Access) [CompactSpace X]
    (hp : Continuous p) (hu : ∀ b, p b ∉ post) (hw : ∀ n, Continuous (W n))
    (h0 : ∀ b, full (W 0 b) = p b) (he : ∀ n b, full (W (n+1) b) = W n b)
    (ht : Tendsto (fun n => W n i) atTop (𝓝 0)) (s : ℝ) :
    ∀ᶠ n in atTop, ∀ b, W n b ∈ P.lobe s := by
  have hh (n : ℕ) (b : X) : full^[n+1] (W n b) = p b := by
    induction n with
    | zero => simpa using h0 b
    | succ n ih => rw [iterate_succ_apply,he,ih]
  have hl := continuation hp hu hw hh (fun n => Nat.succ_pos n) ht
  have hc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp hl
  have hs : ∀ᶠ n in atTop, range (W n) ⊆ ball 0 P.r := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc P.r P.pos] with n hn
    rintro _ ⟨b,rfl⟩
    exact mem_ball.mpr (by rw [dist_comm]; exact hn b (mem_univ b))
  have hz (n : ℕ) : 0 ∉ range (W n) := by
    rintro ⟨b,hb⟩
    have h := hh n b
    rw [hb,HornAttraction.iterate_zero] at h
    exact hu b (Or.inl h.symm)
  have hm (n : ℕ) : MapsTo full (range (W (n+1))) (range (W n)) := by
    rintro _ ⟨b,rfl⟩
    exact ⟨b,(he n b).symm⟩
  filter_upwards [P.entry (fun n => isCompact_range (hw n)) hz hm hs s] with n hn b
  exact hn (mem_range_self b)

end LeanLibrary.RepellingAccess
