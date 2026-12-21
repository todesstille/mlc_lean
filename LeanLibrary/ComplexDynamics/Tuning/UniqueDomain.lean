module

public import LeanLibrary.ComplexDynamics.Tuning.FiniteAction

/-! Closed obstructions to uniqueness for finite compositions of marked tunings. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ParabolicRoots LeanLibrary.FiniteExceptions
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
open CriticalRay
namespace Root

variable {P Q : Root} {x y z : ℂ} {n : ℕ} {S : Set ℂ}

instance countableRoot : Countable Root := by
  let S := ⋃ k : ℕ, rootParameters (k+1)
  have hc : S.Countable := countable_iUnion fun k => (finite_roots (Nat.succ_pos k)).countable
  have hm (P : Root) : P.point ∈ S := by
    obtain ⟨K,hK,_⟩ := unique_root_component P.parabolic
    have hp : 0 < P.time := LeanLibrary.MilnorUniformization.positive hK.1
    refine mem_iUnion.mpr ⟨P.time-1,?_⟩
    rw [Nat.sub_add_cancel hp]
    exact ⟨K,hK⟩
  let : Countable S := hc.to_subtype
  let F : Root → S := fun P => ⟨P.point,hm P⟩
  have hi : Injective F := by
    intro P Q he
    have hp : P.point = Q.point := congrArg Subtype.val he
    exact Root.ext hp (order_unique P.parabolic (hp.symm ▸ Q.parabolic))
  exact hi.countable

theorem compact_graph_of_ne_cusp (hp : P ≠ cusp) :
    IsCompact {p : ℂ × ℂ | P.Acts p.1 p.2} := by
  simp_rw [P.wake_action (frame hp).wake]
  exact full_graph_compact (frame hp).wake

/-- Two distinct lifts separated at a prescribed scale. -/
def separated (P : Root) (n : ℕ) : Set ℂ :=
  {y | ∃ x z, P.Acts x y ∧ P.Acts z y ∧ 1 / ((n:ℝ)+1) ≤ dist x z}

theorem separated_closed (P : Root) (n : ℕ) : IsClosed (separated P n) := by
  by_cases hp : P = cusp
  · subst P
    convert isClosed_empty (X := ℂ) using 1
    ext y
    simp [separated]
    positivity
  let S := {p : ℂ × ℂ | P.Acts p.1 p.2}
  have hk : IsCompact S := compact_graph_of_ne_cusp hp
  let C := {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1.2 = p.2.2 ∧
    1 / ((n:ℝ)+1) ≤ dist p.1.1 p.2.1}
  have hc : IsClosed C :=
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)).inter
      (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist
        (continuous_fst.comp continuous_snd)))
  have he : separated P n = (fun p => p.1.2) '' ((S ×ˢ S) ∩ C) := by
    ext y
    constructor
    · rintro ⟨x,z,hx,hz,hd⟩
      exact ⟨((x,y),(z,y)),⟨⟨hx,hz⟩,rfl,hd⟩,rfl⟩
    rintro ⟨⟨⟨x,a⟩,⟨z,b⟩⟩,⟨⟨hx,hz⟩,he,hd⟩,rfl⟩
    change a = b at he
    subst b
    exact ⟨x,z,hx,hz,hd⟩
  rw [he]
  exact (((hk.prod hk).inter_right hc).image (continuous_snd.comp continuous_fst)).isClosed

/-- Push exceptional sets down a finite chain of straightenings.
At each step we include every possible lift in the full marked relation. -/
def push : List Root → Set ℂ → Set ℂ
  | [], S => S
  | P :: L, S => {y | ∃ x ∈ push L S, P.Acts x y}

theorem push_closed (L : List Root) (hs : IsClosed S) : IsClosed (push L S) := by
  induction L with
  | nil => exact hs
  | cons P L ih =>
    by_cases hp : P = cusp
    · subst P
      simpa [push] using ih
    let B := {p : ℂ × ℂ | P.Acts p.1 p.2}
    have hk : IsCompact B := compact_graph_of_ne_cusp hp
    have he : push (P :: L) S = Prod.snd '' (B ∩ Prod.fst ⁻¹' push L S) := by
      ext y
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨(x,y),⟨h,hx⟩,rfl⟩
      rintro ⟨⟨x,y⟩,⟨h,hx⟩,rfl⟩
      exact ⟨x,hx,h⟩
    rw [he]
    exact ((hk.inter_right (ih.preimage continuous_fst)).image continuous_snd).isClosed

/-- The parameters in the closure of the component union where no
finite chain leads to a nonsingleton inverse fiber. -/
def uniqueDomain : Set ℂ :=
  closure componentUnion ∩ {y | ∀ (L : List Root) (P : Root) (n : ℕ),
    y ∉ push L (separated P n)}

theorem domain_gdelta : IsGδ uniqueDomain := by
  refine isClosed_closure.isGδ.inter ?_
  simp only [ofPred_forall]
  exact IsGδ.iInter fun L => IsGδ.iInter fun P => IsGδ.iInter fun n =>
    (push_closed L (separated_closed P n)).isOpen_compl.isGδ

/-- A class on which all lifts exist uniquely and stay in the class
is contained in the simultaneous domain. -/
theorem subset_domain (hs : S ⊆ closure componentUnion)
    (hu : ∀ (P : Root) (y : ℂ), y ∈ S → ∃! x, P.Acts x y)
    (hi : ∀ (P : Root) (x y : ℂ), P.Acts x y → y ∈ S → x ∈ S) :
    S ⊆ uniqueDomain := by
  intro y hy
  refine ⟨hs hy,?_⟩
  intro L P n
  clear hs
  induction L generalizing y with
  | nil =>
    rintro ⟨a,b,ha,hb,h⟩
    rw [(hu P y hy).unique ha hb,dist_self] at h
    exact (by positivity : 0 < 1 / ((n:ℝ)+1)).not_ge h
  | cons Q L ih =>
    rintro ⟨x,hx,h⟩
    exact ih (hi Q x y h hy) hx

theorem components_in_domain : componentUnion ⊆ uniqueDomain :=
  subset_domain subset_closure (fun P _ h => P.acts_unique h) (fun _ _ _ h => acts_mem h)

theorem finite_in_domain (hy : PostcriticallyFinite y) : y ∈ uniqueDomain :=
  subset_domain (S := {z | PostcriticallyFinite z}) (fun _ h => in_closure h)
    (fun P _ h => P.finite_unique h) (fun _ _ _ h => (acts_finite h).mpr) hy

theorem domain_closure : closure uniqueDomain = closure componentUnion :=
  subset_antisymm (closure_minimal (fun _ h => h.1) isClosed_closure)
    (closure_mono components_in_domain)

theorem domain_unique (P : Root) (hy : y ∈ uniqueDomain) : ∃! x, P.Acts x y := by
  obtain ⟨f,_,he,_,hr⟩ := simultaneous hy.1
  have ha : P.Acts (f P) y := by simpa only [tune_cusp,he] using hr P cusp
  refine ⟨f P,ha,fun x hx => ?_⟩
  by_contra hn
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  exact hy.2 [] P n ⟨x,f P,hx,ha,h.le⟩

theorem domain_invariant (hy : y ∈ uniqueDomain) (hx : P.Acts x y) : x ∈ uniqueDomain := by
  obtain ⟨f,_,he,hf,hr⟩ := simultaneous hy.1
  have ha : P.Acts (f P) y := by simpa only [tune_cusp,he] using hr P cusp
  exact ⟨(P.domain_unique hy).unique ha hx ▸ hf P,
    fun L Q n h => hy.2 (P :: L) Q n ⟨x,h,hx⟩⟩

theorem domain_action (P Q : Root) (hy : y ∈ uniqueDomain) (x : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y := by
  obtain ⟨f,_,he,_,hr⟩ := simultaneous hy.1
  have ha (R : Root) : R.Acts (f R) y := by simpa only [tune_cusp,he] using hr R cusp
  constructor
  · intro h
    rw [((P.tune Q).domain_unique hy).unique h (ha _)]
    exact ⟨f Q,hr P Q,ha Q⟩
  rintro ⟨z,hz,hz'⟩
  obtain rfl := (Q.domain_unique hy).unique hz' (ha Q)
  rw [(P.domain_unique (domain_invariant hy (ha Q))).unique hz (hr P Q)]
  exact ha _

end Root

end LeanLibrary.Tuning
