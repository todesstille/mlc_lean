module

public import LeanLibrary.ComplexDynamics.EscapePaths.LongMotion

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

def splitTime (t : J) : J := projIcc 0 1 zero_le_one (2*t.val)
def restTime (t : J) : J := projIcc 0 1 zero_le_one (2*t.val-1)
def splice {A : Type} (b f : J → A) (t : J) :=
  if t.val ≤ 1/2 then b (splitTime t) else f (restTime t)

@[simp] theorem splice_start {A : Type} {b f : J → A} : splice b f 0 = b 0 := by
  simp [splice,splitTime,projIcc]

@[simp] theorem splice_end {A : Type} {b f : J → A} : splice b f 1 = f 1 := by
  simp [splice,restTime,projIcc]; norm_num

theorem splice_mid {A : Type} {b f : J → A} {t : J} (ht : t.val = 1/2)
    (he : b 1 = f 0) : b (splitTime t) = f (restTime t) := by
  have hh : splitTime t = 1 := by apply Subtype.ext; simp [splitTime,projIcc,ht]
  have hr : restTime t = 0 := by apply Subtype.ext; simp [restTime,projIcc,ht]
  rwa [hh,hr]

theorem split_cont : Continuous splitTime :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
theorem rest_cont : Continuous restTime :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

theorem splice_cont (hb : Continuous b) (hf : Continuous f) (he : b 1 = f 0) :
    Continuous (splice b f) :=
  continuous_if_le continuous_subtype_val continuous_const
    (hb.comp split_cont).continuousOn (hf.comp rest_cont).continuousOn
    (fun _ ht => splice_mid ht he)

theorem splice_joint (hp : ContinuousOn (uncurry P) (univ ×ˢ K))
    (ht : ContinuousOn (uncurry T) (univ ×ˢ K)) (he : EqOn (P 1) (T 0) K) :
    ContinuousOn (uncurry (splice P T)) (univ ×ˢ K) := by
  let S := (univ : Set J) ×ˢ K
  let u := fun p : S => p.val.1
  let z := fun p : S => p.val.2
  have hu : Continuous u := continuous_fst.comp continuous_subtype_val
  have hz : Continuous z := continuous_snd.comp continuous_subtype_val
  have h₁ := hp.comp_continuous ((split_cont.comp hu).prodMk hz)
    (fun p => ⟨mem_univ _,p.property.2⟩)
  have h₂ := ht.comp_continuous ((rest_cont.comp hu).prodMk hz)
    (fun p => ⟨mem_univ _,p.property.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := continuous_if_le (continuous_subtype_val.comp hu) (continuous_const (y := 1/2))
    h₁.continuousOn h₂.continuousOn (fun p h =>
      splice_mid (b := fun t => P t (z p)) (f := fun t => T t (z p)) h (he p.property.2))
  convert hh using 1
  ext p
  change (if (u p).val ≤ 1/2 then P (splitTime (u p)) else T (restTime (u p))) (z p) = _
  rw [ite_apply]
  rfl

end LeanLibrary.EscapePaths
