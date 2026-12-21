module

public import LeanLibrary.ComplexDynamics.EscapePaths.Oscillation

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {γ : ℝ → ℂ} {b : ℝ} {x : ℕ → ℂ} {l : Filter ℝ}

/-- Data near the open end of a parameter path. No uniform annulus
for the parameter is postulated. -/
structure Flight (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (γ : ℝ → ℂ) (b : ℝ) (p : ℂ) : Prop where
  active : ∀ᶠ t in 𝓝[<] b, Active F D k (γ t) ∧ ContinuousAt γ t
  last : Tendsto (mark F k ∘ γ) (𝓝[<] b) (𝓝 p)
  outside : p ∉ D

structure Cluster (F : ℂ → ℂ) (k : ℕ) (γ : ℝ → ℂ) (b : ℝ)
    (l : Filter ℝ) (x : ℕ → ℂ) : Prop where
  fine : l ≤ 𝓝[<] b
  conv : ∀ i ≤ k, Tendsto (mark F i ∘ γ) l (𝓝 (x i))

theorem Flight.cluster (h : Flight F D k γ b p) (s : Sheet F D) :
    ∃ x : ℕ → ℂ, Cluster F k γ b (Ultrafilter.of (𝓝[<] b)) x := by
  let L := Ultrafilter.of (𝓝[<] b)
  have hl : (L : Filter ℝ) ≤ 𝓝[<] b := Ultrafilter.of_le _
  have hx (i : ℕ) (hi : i ≤ k) : ∃ z, Tendsto (mark F i ∘ γ) (L : Filter ℝ) (𝓝 z) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,h.last.mono_left hl⟩
    have hu : ↑(L.map (mark F i ∘ γ)) ≤ 𝓟 (closure D) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (h.active.filter_mono hl).mono fun _ ht => subset_closure (ht.1 i hi)
    obtain ⟨z,_,hz⟩ := s.bd.isCompact_closure.ultrafilter_le_nhds _ hu
    exact ⟨z,by rw [Ultrafilter.coe_map] at hz; exact hz⟩
  choose! x hh using hx
  exact ⟨x,hl,hh⟩

theorem Flight.along (h : Flight F D k γ b p) (s : Sheet F D) (hi : i < k) :
    ∀ᶠ t in 𝓝[<] b, (mark F i ∘ γ) t ∈ D ∧ ContinuousAt (mark F i ∘ γ) t :=
  h.active.mono fun _ ht => ⟨ht.1 i hi,(s.analytic ht.1 hi.le).continuousAt.comp ht.2⟩

theorem Cluster.start (a : Cluster F k γ b l x) : Tendsto γ l (𝓝 (x 0)) :=
  a.conv 0 (Nat.zero_le k)

variable [l.NeBot]

theorem Cluster.last (a : Cluster F k γ b l x) (h : Flight F D k γ b p) : x k = p :=
  tendsto_nhds_unique (a.conv k le_rfl) (h.last.mono_left a.fine)

theorem Cluster.next (a : Cluster F k γ b l x) (s : Sheet F D)
    (hi : i < k) (hx : x i ∈ D) : x (i+1) = x 0 * F (x i) :=
  tendsto_nhds_unique (a.conv _ hi)
    (a.start.mul ((s.hol _ hx).continuousAt.tendsto.comp (a.conv i hi.le)))

theorem Cluster.nz (a : Cluster F k γ b l x) (h : Flight F D k γ b p) (s : Sheet F D)
    (hi : i ≤ k) : x i ≠ 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [a.last h]
    exact fun he => h.outside (he.symm ▸ s.inside)
  | of_succ i hi ih =>
    intro he
    exact ih (by rw [a.next s hi (he.symm ▸ s.inside),he,s.fixed,mul_zero])

theorem Cluster.first (a : Cluster F k γ b l x) (h : Flight F D k γ b p) (s : Sheet F D) :
    ∃ j ≤ k, Exit F D j (x 0) ∧ mark F j (x 0) = x j := by
  classical
  have hex : ∃ i, x i ∉ D := ⟨k,by rw [a.last h]; exact h.outside⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex (by rw [a.last h]; exact h.outside)
  have hh (i : ℕ) (hi : i < j) : x i ∈ D := not_not.mp (Nat.find_min hex hi)
  have he (i : ℕ) (hi : i ≤ j) : mark F i (x 0) = x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [advance,ih (by omega),a.next s (by omega) (hh i hi)]
  refine ⟨j,hj,⟨fun i hi => (he _ hi.le).symm ▸ hh i hi,?_⟩,he _ le_rfl⟩
  rw [he _ le_rfl]
  exact Nat.find_spec hex

end LeanLibrary.EscapePaths
