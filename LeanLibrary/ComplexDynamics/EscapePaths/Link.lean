module

public import LeanLibrary.ComplexDynamics.EscapePaths.Corridor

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

def Link (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (W : ℕ → J → ℂ → ℂ) (k l : ℕ) (u v : ℂ) :=
  ∃ (K : Set ℂ) (x y : ℕ → ℂ), IsCompact K ∧
    Realizes G W k u x ∧ Realizes G W l v y ∧
    ∀ᶠ n in atTop, JoinedIn (K ∩ escaping E n) (x n) (y n)

theorem Link.trans (h : Link G E W i j u v) (h' : Link G E W j k v w) :
    Link G E W i k u w := by
  obtain ⟨K,x,y,hk,hx,hy,h₁⟩ := h
  obtain ⟨S,z,t,hs,hz,ht,h₂⟩ := h'
  refine ⟨K ∪ S,x,t,hk.union hs,hx,ht,?_⟩
  filter_upwards [h₁,h₂,hy.exact hz.limit hz.eqn] with n hn hm he
  rw [he] at hm
  exact (hn.mono
    (inter_subset_inter (subset_union_left) (Subset.refl _))).trans
      (hm.mono (inter_subset_inter (subset_union_right) (Subset.refl _)))

theorem Link.symm (h : Link G E W i j u v) : Link G E W j i v u := by
  obtain ⟨K,x,y,hk,hx,hy,h₁⟩ := h
  exact ⟨K,y,x,hk,hy,hx,h₁.mono fun _ hn => hn.symm⟩

theorem join_three (s : Sheet F D) (hg : Family F D G) (hr : Reads F D G E)
    (hb : MarkedPath F D (k+1) b₁ q₁) (hc : TargetMotion E q₁ C₁)
    (ha : Anchor F D k a R η) (hm : Middle E a (phaseMark F k a) R η H)
    (hb' : MarkedPath F D k b₂ q₂) (hc' : TargetMotion E q₂ C₂)
    (hx : dist (b₁ 1) a < R) (hy : dist (b₂ 0) a < R)
    (hl : Tendsto (uncurry (fun n => H n 0)) (atTop ×ˢ 𝓝 (b₁ 1))
      (𝓝 (phaseMark F k (b₁ 1))))
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b₁ 1),
      G p.1 (p.2,H p.1 0 p.2) = C₁ p.1 1 p.2)
    (he' : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b₂ 0), H p.1 1 p.2 = C₂ p.1 0 p.2)
    (hs : Meets C₁ W 0 0) (ht : Meets C₂ W 1 0) :
    Link G E W (k+1) k (b₁ 0) (b₂ 1) := by
  obtain ⟨r,δ,_,hd⟩ := hb.safe_disks s zero_lt_one
  obtain ⟨r',δ',_,hd'⟩ := hb'.safe_disks s zero_lt_one
  obtain ⟨K,hK,x,y,hx',hy',hh⟩ := remove_step s hg hr hb hd
    (hc.outside hb.cont hd.phase.pos) ha hm hb' hd' (hc'.outside hb'.cont hd'.phase.pos)
    hx hy hl he he'
  have h₁ : Realizes G C₁ (k+1) (b₁ 0) x :=
    ⟨hx',hh.mono fun _ hn => hn.2.1,_,mul_pos two_pos hd.phase.pos,hh.mono fun _ hn => hn.2.2.2.1⟩
  let T (n : ℕ) (_ : J) := C₂ n 1
  have h₂ : Realizes G T k (b₂ 1) y :=
    ⟨hy',hh.mono fun _ hn => hn.2.2.1,_,mul_pos two_pos hd'.phase.pos,hh.mono fun _ hn => hn.2.2.2.2⟩
  exact ⟨K,x,y,hK,h₁.change hs,h₂.change ht,hh.mono fun _ hn => hn.1⟩

end LeanLibrary.EscapePaths
