module

public import LeanLibrary.ComplexDynamics.RightAccess.Result

/-! Separation by two moving cuts in the proof of Kapiamba (v1), Lemma 3.4. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlidingCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.SquareLogarithm LeanLibrary.RayComplement LeanLibrary.RayReciprocity

local notation "J" => unitInterval
variable {P A L : J → ℂ} {H : J × J → ℂ} {x : ℂ}

def ratio (P : J → ℂ) (z : ℂ) := (P 1-z)/(P 0-z)
def actual (P : J → ℂ) (z : ℂ) := pathBranch (fun t => (P t-z)/(P 0-z)) 1
def straight (P : J → ℂ) (z : ℂ) := Complex.log (P 1-z) - Complex.log (P 0-z)

theorem branches {M : J → ℂ} (hl : Continuous L) (hm : Continuous M)
    (he : ∀ s, Complex.exp (L s) = Complex.exp (M s)) (s t : J) :
    L s = M s ↔ L t = M t := by
  have hh (u : J) (h : L u = M u) : L = M := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hl hm ?_ u h
    exact funext fun v => Subtype.ext (he v)
  constructor
  · intro h; exact congrFun (hh s h) t
  · intro h; exact congrFun (hh t h) s

theorem actual_on (hp : Continuous P) (ha : Continuous A) (hn : ∀ t s, P t ≠ A s) :
    Continuous (actual P ∘ A) ∧ ∀ s, Complex.exp (actual P (A s)) = ratio P (A s) := by
  let K (p : J × J) := (P p.1-A p.2)/(P 0-A p.2)
  have hc : Continuous K := ((hp.comp continuous_fst).sub (ha.comp continuous_snd)).div
    (continuous_const.sub (ha.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hn 0 p.2))
  obtain ⟨W,hw,he,hz⟩ := square_lift hc (fun p => div_ne_zero (sub_ne_zero.mpr (hn _ _))
    (sub_ne_zero.mpr (hn _ _))) (fun s => div_self (sub_ne_zero.mpr (hn 0 s)))
  have eq (s : J) : actual P (A s) = W (1,s) := by
    have Hs : PathLog (fun t => K (t,s)) (fun t => W (t,s)) :=
      ⟨hw.comp (continuous_id.prodMk continuous_const),hz s,fun t => he (t,s)⟩
    exact congrFun (path_branch_eq Hs) 1
  constructor
  · rw [show actual P ∘ A = fun s => W (1,s) from funext eq]
    exact hw.comp (continuous_const.prodMk continuous_id)
  · intro s; rw [eq]; exact he (1,s)

theorem along (hp : Continuous P) (ha : Continuous A) (hn : ∀ t s, P t ≠ A s)
    (hl : Continuous L) (he : ∀ s, Complex.exp (L s) = ratio P (A s)) :
    actual P (A 0) = L 0 ↔ actual P (A 1) = L 1 := by
  obtain ⟨hc,hh⟩ := actual_on hp ha hn
  exact branches hc hl (fun s => (hh s).trans (he s).symm) 0 1

end LeanLibrary.SlidingCuts
