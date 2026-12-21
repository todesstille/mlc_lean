module

public import LeanLibrary.ComplexDynamics.Tuning.RootFactors

/-! Substituting return windows at a nested pair of roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.ClosedWake
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.RayExceptions LeanLibrary.WakeBoundary
open LeanLibrary.PeriodicParameterLanding LeanLibrary.FiniteRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ReturnLocus LeanLibrary.OrientedSectors LeanLibrary.PeriodicSpacing
open LeanLibrary.UnitFractionOrbit LeanLibrary.CharacteristicPair

open LeanLibrary.FiniteExceptions LeanLibrary.CenterRootBijection LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParameterFibers LeanLibrary.SatelliteWakeMark

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

/-- Align both endpoints using the same integral translate. -/
theorem align_nested (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hr : r ∈ returnLocus a b m w) :
    ∃ l : ℤ, ∀ t ∈ Icc d e, t+l ∈ Icc a b := by
  have he (z : ℝ) (hz : z = d ∨ z = e) : ∃ l : ℤ, z+l ∈ Icc a b := by
    have hu : direction z ∈ parameterAccess r := by
      rw [root_access g]
      rcases hz with rfl|rfl <;> simp
    obtain ⟨t,ht,ht'⟩ := orbit_in_arc h (parabolic_cantor h hr hu) 0
    change direction z = direction t at ht'
    obtain ⟨l,rfl⟩ := equal_phase_period ht'.symm
    exact ⟨l,ht⟩
  obtain ⟨l,hl⟩ := he d (Or.inl rfl)
  obtain ⟨k,hk⟩ := he e (Or.inr rfl)
  have hde := (root_portrait g).2.choose_spec.lower
  have hlk : l = k := by
    have hp : (l:ℝ) < k+1 := by linarith [hl.2,hk.1]
    have hq : (k:ℝ) < l+1 := by linarith [hl.1,hk.2]
    have hp' : l < k+1 := by exact_mod_cast hp
    have hq' : k < l+1 := by exact_mod_cast hq
    omega
  subst k
  exact ⟨l,fun t ht => ⟨hl.1.trans (by linarith [ht.1]),le_trans (by linarith [ht.2]) hk.2⟩⟩

def edge (d e : ℝ) (j : Bool) : ℝ := if j then e else d

/-- A single inner branch is exactly a complete word of outer
branches. This includes both constant itineraries. -/
theorem block_branch (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hr : r ∈ returnLocus a b m w)
    (hp : n+1 = (m+1)*N) {j : Bool} (hu : u ∈ digitArc d e n j) :
    ∀ i : Fin N, (squareIter (m+1))^[i.val] u ∈
      digitArc a b m (digits a b m N (direction (edge d e j)) i) := by
  obtain ⟨l,hl⟩ := align_nested h g hh hg hr
  let z := edge d e j
  have hx : direction z ∈ parameterAccess r := by
    rw [root_access g]
    cases j <;> simp [z,edge]
  have hz : z ∈ Icc d e := by
    have hd := (root_portrait g).2.choose_spec.lower.le
    cases j <;> simp [z,edge,hd]
  let S := digits a b m N (direction z)
  have hv := parabolic_cantor h hr hx
  have hf : periodicDirection ((m+1)*N) (direction z) := by
    rw [← hp]
    exact ((periodic_parameter_pair (root_portrait g).1 (wake_long g)).2 _ hx).1
  have he : pullWord a b m S (z+l) = z+l := by
    apply gap_injective (root_portrait h).2.choose_spec.upper (word_maps h _ (hl _ hz)) (hl _ hz)
    rw [direction_periodic z l]
    symm
    apply (word_trace h S (hl _ hz)).mpr
    rw [iter_squareIter,direction_periodic]
    exact ⟨hf.2,orbit_read h (show direction z ∈ returnAngles a b m N from ⟨hf,hv⟩)⟩
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := hu
  have hi : pullWord a b m S (t+l) = pullAngle d e n j t + l := by
    have hs := word_difference (α:=a) (β:=b) (m:=m) S (t+l) (z+l)
    rw [he,← pow_mul,← hp,add_sub_add_right_eq_sub] at hs
    change _ = z + (t-z)/(2:ℝ)^(n+1) + l
    linarith
  exact ((word_trace h S (u:=direction (pullAngle d e n j t)) (hl _ ht)).mp
    (by rw [hi,direction_periodic])).2

theorem block_trace (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hr : r ∈ returnLocus a b m w)
    (hp : n+1 = (m+1)*N) (hu : u ∈ closedWindows d e n) :
    ∀ i : Fin N, (squareIter (m+1))^[i.val] u ∈
      digitArc a b m (digits a b m N (direction (edge d e (readDigit d e n u))) i) := by
  rcases hu with hu|hu <;> rw [read_digit g hu] <;> exact block_branch h g hh hg hr hp hu

theorem nested_cantor (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hr : r ∈ returnLocus a b m w)
    (hp : n+1 = (m+1)*N) : angularCantor d e n ⊆ angularCantor a b m := by
  intro u hu i
  have hn : 0 < N := Nat.pos_of_ne_zero (fun he => by simp [he] at hp)
  have ht := block_trace h g hh hg hr hp (hu (i / N)) ⟨i % N,Nat.mod_lt _ hn⟩
  simp only [iter_squareIter,← square_comp,hp,Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod] at ht
  generalize digits _ _ _ _ _ _ = b' at ht
  cases b'
  · exact Or.inl ht
  · exact Or.inr ht

namespace Root

variable {P Q X Y : Root}

/-- Transitivity of prefix containment, before any use of associativity. -/
theorem prefix_trans (P Q X : Root) : ∃ Y, P.tune Y = (P.tune Q).tune X := by
  by_cases h : P = cusp
  · rw [h]; exact ⟨_,cusp_tune _⟩
  have g : P.tune Q ≠ cusp := nontrivial.mp (by
    rw [tune_time]
    exact (nontrivial.mpr h).trans_le (Nat.le_mul_of_pos_right _ Q.positive))
  let Z := (P.tune Q).tune X
  have hc := ((prefix_iff g).mp (show ∃ Y, (P.tune Q).tune Y = Z from ⟨X,rfl⟩))
  have hr := ((prefix_iff h).mp (show ∃ Y, P.tune Y = P.tune Q from ⟨Q,rfl⟩))
  have hk : (frame g).m+1 = ((frame h).m+1)*Q.time := by
    rw [(frame g).length,(frame h).length,tune_time]
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray Z.parabolic
  have hx : u ∈ parameterAccess Z.point := ⟨hl,_,Z.positive,hu.1⟩
  have hv := nested_cantor (frame h).wake (frame g).wake (frame h).narrow (frame g).narrow
    hr hk (parabolic_cantor (frame g).wake hc hx)
  apply (prefix_iff h).mpr
  exact (return_angle_iff (frame h).wake Z.positive
    (periodic_multiple hu.1 (dvd_mul_left _ _)) hl).mp ⟨periodic_multiple hu.1 (dvd_mul_left _ _),hv⟩

/-- An irreducible center is indexed by the root of its component.
Irreducibility is different from primitivity of that component. -/
def Atom (P : Root) : Prop :=
  P ≠ cusp ∧ ∀ X Y : Root, X.tune Y = P → X = cusp ∨ Y = cusp

theorem atom_first (hp : P.Atom) (hq : Q.Atom) (he : P.tune X = Q.tune Y) :
    P = Q ∧ X = Y := by
  have h : P = Q := by
    rcases prefix_comparable he with ⟨R,hR⟩|⟨R,hR⟩
    · have := (hq.2 _ _ hR).resolve_left hp.1
      rwa [this,tune_cusp] at hR
    · have := (hp.2 _ _ hR).resolve_left hq.1
      rw [this,tune_cusp] at hR
      exact hR.symm
  subst Q
  exact ⟨rfl,P.left_cancel he⟩

theorem right_shorter (hp : P ≠ cusp) (X : Root) : X.time < (P.tune X).time := by
  rw [tune_time]
  exact lt_mul_of_one_lt_left X.positive (nontrivial.mpr hp)

theorem atom_prefix (P : Root) (hp : P ≠ cusp) :
    ∃ A X : Root, A.Atom ∧ A.tune X = P := by
  by_cases ha : P.Atom
  · exact ⟨P,cusp,ha,tune_cusp P⟩
  have he : ¬ ∀ X Y : Root, X.tune Y = P → X = cusp ∨ Y = cusp :=
    fun ht => ha ⟨hp,ht⟩
  push Not at he
  obtain ⟨X,Y,hxy,hx,hy⟩ := he
  have hl : X.time < P.time := by
    rw [← hxy,tune_time]
    exact lt_mul_of_one_lt_right X.positive (nontrivial.mpr hy)
  obtain ⟨A,B,hA,hB⟩ := atom_prefix X hx
  obtain ⟨Z,hZ⟩ := prefix_trans A B Y
  rw [hB,hxy] at hZ
  exact ⟨A,Z,hA,hZ⟩
termination_by P.time

/-- Evaluate from right to left by genuine tuning, with no hypothesis
on associativity and no use of density of centers. -/
def evaluate : List {P : Root // P.Atom} → Root
  | [] => cusp
  | P :: ps => P.val.tune (evaluate ps)

theorem evaluate_surjective (P : Root) : ∃ ps, evaluate ps = P := by
  by_cases hp : P = cusp
  · exact ⟨[],hp.symm⟩
  obtain ⟨A,X,ha,he⟩ := atom_prefix P hp
  have hl : X.time < P.time := he ▸ right_shorter ha.1 X
  obtain ⟨xs,hx⟩ := evaluate_surjective X
  exact ⟨⟨A,ha⟩::xs,by rw [evaluate,hx,he]⟩
termination_by P.time

theorem evaluate_injective : Injective evaluate := by
  have hn (p : {P : Root // P.Atom}) (ps) : evaluate (p::ps) ≠ cusp := by
    apply nontrivial.mp
    exact (show 1 ≤ (evaluate ps).time from (evaluate ps).positive).trans_lt (right_shorter p.property.1 _)
  intro ps
  induction ps with
  | nil =>
    rintro (_|⟨p,ps⟩) he
    · rfl
    exact (hn p ps he.symm).elim
  | cons p ps ih =>
    rintro (_|⟨q,qs⟩) he
    · exact (hn p ps he).elim
    rw [evaluate,evaluate] at he
    obtain ⟨hp,hq⟩ := atom_first p.property q.property he
    rw [Subtype.ext hp,ih hq]

/-- Every hyperbolic component has a unique right-associated word
of irreducible factors, including the empty word for the cardioid. -/
def words : List {P : Root // P.Atom} ≃ Root :=
  Equiv.ofBijective evaluate ⟨evaluate_injective,evaluate_surjective⟩

end Root

end LeanLibrary.Tuning
