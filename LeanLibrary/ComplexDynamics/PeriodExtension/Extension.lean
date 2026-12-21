module

public import LeanLibrary.ComplexDynamics.PeriodExtension.Period

/-! PeriodExtension — Extension. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodExtension

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

open LeanLibrary.OrientedGerms
variable {M L W d : ℂ} {F G : ℂ → ℂ}

/-- The extension is continuous everywhere, including at the seam.
Only the values and the translation identities on one open left
half-plane are needed. -/
theorem extend (hM : 0 < M.re) (hc : ∀ z : ℂ, z.re < r → ContinuousAt F z)
    (he : ∀ z : ℂ, z.re < r → F (z+M) = F z+L)
    (hv : ∀ z : ℂ, z.re < r → F (z+vertical) = F z+vertical) :
    ∃ G : ℂ → ℂ, Deck G M L ∧ ∀ z : ℂ, z.re < r → G z = F z := by
  choose k hk using (fun z => retreat hM z r)
  let G (z : ℂ) := F (z-(k z : ℂ)*M)+(k z : ℂ)*L
  have formula (z : ℂ) (n : ℕ) (hn : (z-n*M).re < r) :
      G z = F (z-n*M)+n*L := by
    obtain ⟨_,h₁,h₂⟩ := ((coherent hM he (hk z)).and (coherent hM he hn)).exists
    exact h₁.symm.trans h₂
  refine ⟨G,⟨continuous_iff_continuousAt.mpr fun z => ?_,fun z => ?_,fun z => ?_⟩,
    fun z hz => tails hM he hz (k z)⟩
  · obtain ⟨n,hn⟩ := retreat hM z r
    have hh : ContinuousAt (fun w : ℂ => w-n*M) z := continuousAt_id.sub continuousAt_const
    have hh' : ∀ᶠ w in 𝓝 z, (w-n*M).re < r :=
      (Complex.continuous_re.continuousAt.comp hh).eventually (gt_mem_nhds hn)
    have hcomp : ContinuousAt (fun w : ℂ => F (w-n*M)) z := ContinuousAt.comp (f := fun w => w-n*M) (hc _ hn) hh
    exact (hcomp.add (continuousAt_const (y := n*L))).congr
      (hh'.mono fun w hw => (formula w n hw).symm)
  · obtain ⟨n,hn⟩ := retreat hM z r
    have hx : z+M-((n+1:ℕ):ℂ)*M = z-n*M := by push_cast;ring
    rw [formula z n hn,formula (z+M) (n+1) (by rwa [hx]),hx]
    push_cast
    ring
  · obtain ⟨n,hn⟩ := retreat hM z r
    have hx : z+vertical-n*M = z-n*M+vertical := by ring
    rw [formula z n hn,formula (z+vertical) n (by rw [hx,add_re,vertical_re,add_zero];exact hn),
      hx,hv _ hn]
    ring

theorem Deck.translate (h : Deck F M L) (z : ℂ) (n : ℕ) :
    F (z-n*M) = F z - n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h.across (z-((n+1:ℕ):ℂ)*M)
    rw [show z-((n+1:ℕ):ℂ)*M + M = z-n*M by push_cast;ring,ih] at he
    push_cast at he ⊢
    linear_combination -he

theorem Deck.undo (h : Deck F M L) (g : Deck G L M) (hM : 0 < M.re)
    (he : ∀ z : ℂ, z.re < r → G (F z) = z) : LeftInverse G F := by
  intro z
  obtain ⟨n,hn⟩ := retreat hM z r
  have hh := he _ hn
  rw [h.translate,g.translate] at hh
  exact sub_left_inj.mp hh

end LeanLibrary.PeriodExtension
