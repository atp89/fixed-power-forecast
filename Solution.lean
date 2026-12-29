module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Polynomial sampling under locally sparse linear constraints -/

@[expose] public section
noncomputable section
namespace PhaseGrid

open Finset Polynomial
open scoped BigOperators

variable {ι β : Type} [Fintype ι] [DecidableEq ι]

/-- Column j is a polynomial curve, sampled at the parameter x j. -/
def sample (P : ι → ι → ℝ[X]) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (P i j).eval (x j)

/-- An affine constraint is violated at x when this value is zero. -/
def form (a x : ι → ℝ) (b : ℝ) : ℝ := b + ∑ j, a j * x j

-- helpers
private theorem slice (P : ι → ι → ℝ[X]) (d : ℕ)
    (hd : ∀ i j, (P i j).natDegree ≤ d) (x : ι → ℝ) (i : ι) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t, p.eval t = (sample P (Function.update x i t)).det := by
  classical
  let c : Equiv.Perm ι → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ univ.erase i, (P (σ j) j).eval (x j)
  refine ⟨∑ σ : Equiv.Perm ι, C (c σ) * P (σ i) i, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun σ _ =>
      (natDegree_C_mul_le _ _).trans (hd _ _)
  intro t
  rw [eval_finsetSum, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [eval_mul, eval_C]
  unfold c
  rw [mul_assoc, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun j hj => ?_
    simp only [sample, Matrix.of_apply, Function.update_of_ne (mem_erase.mp hj).1]
  · simp [sample]

private theorem updateForm (a x : ι → ℝ) (i : ι) (b t : ℝ) :
    form a (Function.update x i t) b = form a x b + a i * (t - x i) := by
  unfold form
  rw [← add_sum_erase _ (fun j => a j * Function.update x i t j) (mem_univ i),
      ← add_sum_erase _ (fun j => a j * x j) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, a j * Function.update x i t j) =
      ∑ j ∈ univ.erase i, a j * x j := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, Function.update_self]
  ring

private theorem goodValue (p : ℝ[X]) (hp : p ≠ 0) (S B : Finset ℝ)
    (h : p.natDegree + B.card < S.card) :
    ∃ t ∈ S, t ∉ B ∧ p.eval t ≠ 0 := by
  classical
  have hh := Finset.le_card_sdiff B S
  by_contra hn
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun t : ↥(S \ B) => (t : ℝ)) Subtype.val_injective
  · intro t
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp t.property
    exact Classical.byContradiction fun he => hn ⟨t,h1,h2,he⟩
  · rw [Fintype.card_coe]
    omega
-- end helpers

/-- A nonsingular sample of polynomial columns can be moved to prescribed
finite real grids avoiding arbitrary affine hyperplanes. At each coordinate the
grid must exceed the degree plus the number of constraints involving it.
The constraints need not hold at the starting sample. -/
theorem sparseGrid (P : ι → ι → ℝ[X]) (d : ℕ)
    (hd : ∀ i j, (P i j).natDegree ≤ d)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (a : β → ι → ℝ) (b : β → ℝ)
    (active : ι → Finset β) (S : ι → Finset ℝ)
    (cover : ∀ r i, a r i ≠ 0 → r ∈ active i)
    (size : ∀ i, d + (active i).card < (S i).card) :
    ∃ x, (sample P x).det ≠ 0 ∧ (∀ i, x i ∈ S i) ∧
      ∀ r, form (a r) x (b r) = 0 → ∀ i, a r i = 0 := by
  classical
  have step (J : Finset ι) : ∃ x, (sample P x).det ≠ 0 ∧
      (∀ j ∈ J, x j ∈ S j) ∧
      ∀ r, form (a r) x (b r) = 0 → ∀ j ∈ J, a r j = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hP
      exact ⟨x,hx,by simp,by simp⟩
    | @insert i J hi ih =>
      obtain ⟨x,hx,hm,ha⟩ := ih
      obtain ⟨p,hpd,hpe⟩ := slice P d hd x i
      have hp : p ≠ 0 := by
        intro h
        have h1 := hpe (x i)
        simp [h] at h1
        exact hx h1.symm
      let bad : β → ℝ := fun r => x i - form (a r) x (b r) / a r i
      obtain ⟨t,ht,htb,hpt⟩ := goodValue p hp (S i) ((active i).image bad)
        (lt_of_le_of_lt (Nat.add_le_add hpd Finset.card_image_le) (size i))
      refine ⟨Function.update x i t, by rwa [← hpe], ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using ht
        · have hn : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hn]
          exact hm j hj
      intro r hr
      rw [updateForm] at hr
      have hz : a r i = 0 := by
        by_contra hne
        apply htb
        refine mem_image.mpr ⟨r,cover r i hne,?_⟩
        dsimp [bad]
        field_simp
        linarith
      rw [hz, zero_mul, add_zero] at hr
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hz
      · exact ha r hr j hj
  simpa using step univ

variable {α : Type} [Fintype α]

/-- Number of steps in the integer grid, whose endpoints are included. -/
def budget (s : ℕ) := 156*s^2 + 20*s + 2

/-- Sufficient square cutoff for the selected scales and s forcing shifts. -/
def cutoff (s K n : ℕ) := 3 * (K + budget s + 1) + (s+1)*n

-- helpers
private theorem countIncident (s t : ℕ) (hs : 1 ≤ s) (ht : 4*s ≤ t+3) :
    (4*s*(4*s)+4*s*(4*s*(4*s))) ≤
    (t*t+t*(t*t)) + (144*s^2+12*s) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
  have eq : t = (4*(s-1)+1) + u := by omega
  rw [eq]
  have h : s = (s-1)+1 := by omega
  generalize hs' : s - 1 = k at *
  rw [h]
  nlinarith [Nat.zero_le (k^2*u), Nat.zero_le (k*u^2), Nat.zero_le (k*u),
    Nat.zero_le (u^3), Nat.zero_le (u^2)]

private def coeff (w : α → ι → ℝ) : (α × α ⊕ α × α × α) → ι → ℝ
  | .inl (a,b) => w a - w b
  | .inr (a,b,c) => w a + w b - w c

private def outside (w : α → ι → ℝ) (i : ι) : Finset α :=
  univ.filter (fun a => w a i = 0)

private def incident [DecidableEq α] (w : α → ι → ℝ) (i : ι) :
    Finset (α × α ⊕ α × α × α) :=
  let Z := outside w i
  univ \ (Z ×ˢ Z).disjSum (Z ×ˢ (Z ×ˢ Z))

omit [Fintype ι] [DecidableEq ι] in
private theorem covers [DecidableEq α] (w : α → ι → ℝ)
    (r : α × α ⊕ α × α × α) (i : ι) (h : coeff w r i ≠ 0) : r ∈ incident w i := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun he => h ?_⟩
  rcases r with ⟨a,b⟩ | ⟨a,b,c⟩
  · simp [outside] at he
    simp [coeff,he.1,he.2]
  · simp [outside] at he
    simp [coeff,he.1,he.2.1,he.2.2]

omit [Fintype ι] [DecidableEq ι] in
private theorem incidence [DecidableEq α] (w : α → ι → ℝ) (s : ℕ)
    (hs : 1 ≤ s) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3) (i : ι) :
    (incident w i).card ≤ 144*s^2+12*s := by
  have h0 := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => w a i = 0)
  rw [card_univ,hc] at h0
  have ht : 4*s ≤ (outside w i).card + 3 := by
    exact h0.symm.le.trans (Nat.add_le_add_left (hw i) _)
  unfold incident
  dsimp only
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,hc,
      card_disjSum,card_product,card_product,card_product]
  have hh := countIncident s _ hs ht
  omega
-- end helpers

/-- Select bounded integer scales simultaneously. For every set of 4s
linear frequency labels, each coordinate participating in at most three,
there are no accidental coincidences or additive triples. All identities
that hold at the chosen tuple hold as formal linear relations. The
polynomial matrix retains nonzero determinant. -/
theorem triadGrid (s K n : ℕ) (hs : 1 ≤ s)
    (P : ι → ι → ℝ[X])
    (hd : ∀ i j, (P i j).natDegree ≤ 6*s*(2*s+1)+2*s+2)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (w : α → ι → ℝ) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3) :
    ∃ m : ι → ℕ, (∀ i, K < m i ∧ m i ≤ K + budget s + 1 ∧
        3*m i + (s+1)*n ≤ cutoff s K n) ∧
      (sample P (fun i => (m i : ℝ))).det ≠ 0 ∧
      (∀ a b, form (w a - w b) (fun i => (m i : ℝ)) 0 = 0 → w a = w b) ∧
      ∀ a b c, form (w a + w b - w c) (fun i => (m i : ℝ)) 0 = 0 → w a + w b = w c := by
  classical
  let T := Finset.Icc (K+1) (K+budget s+1)
  let S := T.image (fun k : ℕ => (k : ℝ))
  have card : S.card = budget s + 1 := by
    dsimp [S,T]
    rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have size (i : ι) : 6*s*(2*s+1)+2*s+2+(incident w i).card < S.card := by
    rw [card]
    unfold budget
    nlinarith [incidence w s hs hc hw i]
  obtain ⟨x,det,hx,free⟩ := sparseGrid P _ hd hP (coeff w) (fun _ => 0)
    (incident w) (fun _ => S) (covers w) size
  have pick (i : ι) : ∃ k ∈ T, (k : ℝ) = x i := mem_image.mp (hx i)
  choose m hm hm' using pick
  have he : (fun i => (m i : ℝ)) = x := funext hm'
  refine ⟨m,?_,by rw [he]; exact det,?_,?_⟩
  · intro i
    have hh := mem_Icc.mp (hm i)
    unfold cutoff
    omega
  · rw [he]
    intro a b hab
    exact sub_eq_zero.mp (funext (free (.inl (a,b)) hab))
  · rw [he]
    intro a b c hab
    exact sub_eq_zero.mp (funext (free (.inr (a,b,c)) hab))

-- helpers
private theorem smallGap (U : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → t ∉ U := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x U _ ih =>
    obtain ⟨δ,p,h⟩ := ih
    by_cases hx : 0 < x
    · refine ⟨min δ x,lt_min p hx,fun t ht hd => ?_⟩
      rcases lt_min_iff.mp hd with ⟨l,r⟩
      exact fun he => (mem_insert.mp he).elim (ne_of_lt r) (h t ht l)
    · refine ⟨δ,p,fun t ht hd => ?_⟩
      exact fun he => (mem_insert.mp he).elim (fun e => hx (e ▸ ht)) (h t ht hd)

private theorem smallDet {γ : Type} [Fintype γ] (B : γ → Matrix ι ι ℝ[X])
    (h : ∀ a, ((evalRingHom (0 : ℝ)).mapMatrix (B a)).det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ a,
      ((evalRingHom t).mapMatrix (B a)).det ≠ 0 := by
  classical
  obtain ⟨δ,p,g⟩ := smallGap (univ.biUnion (fun a => (B a).det.roots.toFinset))
  refine ⟨δ,p,fun t ht hd a => ?_⟩
  have hn : (B a).det ≠ 0 := by
    intro he
    apply h a
    rw [← RingHom.map_det,he,map_zero]
  rw [← RingHom.map_det]
  intro hz
  exact g t ht hd (mem_biUnion.mpr ⟨a,mem_univ _,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hn).mpr hz)⟩)
-- end helpers

/-- Select frequencies and a common open amplitude interval for a finite
family of polynomial matrices. B records columns with their prescribed
amplitude powers divided out. At nonresonant integer samples, scaling
their constant terms by H must give the same polynomial columns P in
every model. The raw matrices recover the powers d of the amplitude. -/
theorem commonCutoff {γ : Type} [Fintype γ] (s K n : ℕ) (hs : 1 ≤ s)
    (P : ι → ι → ℝ[X]) (hd : ∀ i j, (P i j).natDegree ≤ 6*s*(2*s+1)+2*s+2)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (w : α → ι → ℝ) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3)
    (H : (ι → ℕ) → ι → ℝ) (d : ι → ℕ) (B : (ι → ℕ) → γ → Matrix ι ι ℝ[X])
    (agree : ∀ m : ι → ℕ, (∀ i, K < m i ∧ 3*m i + (s+1)*n ≤ cutoff s K n) →
      (∀ a b, form (w a - w b) (fun i => (m i : ℝ)) 0 = 0 → w a = w b) →
      (∀ a b c, form (w a + w b - w c) (fun i => (m i : ℝ)) 0 = 0 → w a + w b = w c) →
      ∀ a i j, (P i j).eval (m j : ℝ) = H m j * (B m a i j).eval 0) :
    ∃ m : ι → ℕ, (∀ i, K < m i ∧ m i ≤ K + budget s + 1 ∧
        3*m i + (s+1)*n ≤ cutoff s K n) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ a,
        (Matrix.of fun i j => ε ^ d j * (B m a i j).eval ε).det ≠ 0 := by
  obtain ⟨m,hm,hdet,he,ht⟩ := triadGrid s K n hs P hd hP w hc hw
  have ha := agree m (fun i => ⟨(hm i).1,(hm i).2.2⟩) he ht
  have good (a : γ) : ((evalRingHom (0 : ℝ)).mapMatrix (B m a)).det ≠ 0 := by
    have eq : sample P (fun i => (m i : ℝ)) =
        Matrix.of (fun i j => H m j * ((evalRingHom (0 : ℝ)).mapMatrix (B m a)) i j) :=
      Matrix.ext (ha a)
    intro bad
    apply hdet
    rw [eq,Matrix.det_mul_row,bad,mul_zero]
  obtain ⟨δ,p,g⟩ := smallDet (B m) good
  refine ⟨m,hm,δ,p,fun ε hp hl a => ?_⟩
  change (Matrix.of (fun i j => ε ^ d j * ((evalRingHom ε).mapMatrix (B m a)) i j)).det ≠ 0
  rw [Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hp.ne') (g ε hp hl a)

end PhaseGrid
