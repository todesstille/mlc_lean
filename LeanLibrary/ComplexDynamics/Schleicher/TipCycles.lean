module

public import LeanLibrary.ComplexDynamics.Schleicher.TipDeletion

/-! Infinitude and repelling cycles at the nonparabolic attachments. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.RationalLanding LeanLibrary.CriticalVisits
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PhaseCoincidence

variable {x z u : ℂ}
variable {P : Root} {α : ℝ} {a c d : ℂ} {n : ℕ}
variable {j i : ℕ}
variable {t : ℝ} {G : ℂ → ℂ}

/-- For any exponent n of the dyadic denominator, the critical
value after n full return blocks is on a repelling cycle. The return
period here need not be the least period of that cycle. -/
theorem tuned_dyadic_cycle (P : Root) (d : mandelbrotSet) (hu : ‖u‖ = 1) (hn : u ≠ 1)
    (hd : squareIter n u = 1) (hl : ParameterLands u d) :
    let c : ℂ := P.onM d
    let x := (quadraticMap c)^[P.time * n] c
    IsPeriodicPt (quadraticMap c) P.time x ∧ 1 < ‖deriv ((quadraticMap c)^[P.time]) x‖ := by
  dsimp only
  by_cases hp : P = cusp
  · rw [hp,onM_unit,id_eq,show cusp.time = 1 from rfl,one_mul]
    have ht := ray_after (dyadic_dynamic hu hn hd hl).1 d.2 n
    rw [hd] at ht
    have hh := ray_after ht d.2 1
    rw [show squareIter 1 1 = 1 by simp [squareIter]] at hh
    have hf : quadraticMap d ((quadraticMap d)^[n] d) = (quadraticMap d)^[n] d :=
      landing_unique hh.landing ht.landing
    exact ⟨hf,exterior_repels (dyadic_exterior ⟨_,hu,hn,⟨n,hd⟩,hl⟩) hf⟩
  have hw := (frame hp).wake
  have hs := (P.wake_action hw).mp (P.onM_spec d)
  have he := (dyadic_mark hw hs hu hn hd hl n).mpr hd
  have hne := mt hs.cusp.mpr (dyadic_not_root hu hn hd (landing_in_impression hu hl) cusp)
  obtain ⟨_,_,_,_,_,_,G,_⟩ := hs.resolve_left (fun h => hne h.1)
  rw [← (frame hp).length,iterate_mul]
  unfold returnSample at he
  rw [he]
  exact ⟨(trapped_cycle G.piece).fixed,G.repels⟩

theorem nonroot_cycle (P : Root) (ht : z ∈ tunedTips P) (hn : z ≠ P.point) :
    ∃ n : ℕ, let x := (quadraticMap z)^[P.time * n] z
             IsPeriodicPt (quadraticMap z) P.time x ∧
             1 < ‖deriv ((quadraticMap z)^[P.time]) x‖ := by
  obtain ⟨d,⟨u,hu,hu',⟨n,hd⟩,hl⟩,rfl⟩ := (tunedTips_other P).subset ⟨ht,hn⟩
  exact ⟨n,tuned_dyadic_cycle P d hu hu' hd hl⟩

/-- The nonparabolic part of the list is infinite for every copy. -/
theorem infinite_tips (P : Root) : (tunedTips P \ {P.point}).Infinite := by
  let a := fun n : ℕ => 1 / ((n:ℝ)+2)
  have hpos (n : ℕ) : 0 < a n := by unfold a; positivity
  have hlt (n : ℕ) : a n < 1 := by
    unfold a
    exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hanti : StrictAnti a := by
    intro i j h
    exact one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < i+2)
      (by exact_mod_cast Nat.add_lt_add_right h 2)
  have exist (n : ℕ) : ∃ t ∈ Ioo (a (n+1)) (a n), ∃ d : mandelbrotSet,
      (d:ℂ) ∈ dyadicTips ∧ TipAngle d (direction t) := by
    obtain ⟨t,ht,x,hx,he⟩ := dyadic_sample (hanti (Nat.lt_succ_self n))
      (by linarith [hlt n,hpos (n+1)])
    exact ⟨t,ht,⟨x,tip_member he.1 he.2.2⟩,hx,he⟩
  choose t ht d hd he using exist
  have hu (n : ℕ) : t n ∈ Ico 0 1 :=
    ⟨((hpos _).trans (ht n).1).le,(ht n).2.trans (hlt _)⟩
  have hs : StrictAnti t := by
    intro i j h
    exact ((ht j).2.trans_le (hanti.antitone (Nat.succ_le_of_lt h))).trans (ht i).1
  rw [tunedTips_other]
  refine infinite_of_injective_forall_mem (f := fun n => (P.onM (d n):ℂ)) ?_
    (fun n => ⟨_,hd n,rfl⟩)
  intro i j hij
  have hh := P.closedEmbedding_onM.injective (Subtype.ext hij)
  exact hs.injective (unit_lift_unique (hu i) (hu j) ((he i).unique (hh.symm ▸ he j)))

end LeanLibrary.Schleicher
