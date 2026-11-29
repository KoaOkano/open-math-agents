import OMAStatements.S_oeis_a368539

/-!
# Ordering matrices that maximize the sum of entries of their square

The score is the scalar product of row sums and column sums. Exchanging two entries of one row orders all rows by row sum. Transposition gives the corresponding assertion for columns. If two rows had equal sums, swapping two entries would preserve optimality and their tied row sums but separate their column sums. This excludes ties and identifies the common order with the diagonal order.

Source: https://oeis.org/A368539
-/

-- Credit: @KoaOkano

namespace A368539Proof
open OMA.S_oeis_a368539

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def row (A : Mat n) (i : Fin n) : ℤ := ∑ j, (A i j : ℤ)
def col (A : Mat n) (j : Fin n) : ℤ := ∑ i, (A i j : ℤ)

theorem score_sum (A : Mat n) : (score A : ℤ) = ∑ k, col A k * row A k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, (A i k : ℤ) * (A k j : ℤ) := by
      simp only [score, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, (A i k : ℤ) * (A k j : ℤ) := Finset.sum_comm
    _ = _ := by
      simp only [row, col, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

/-- Exchange two entries of one row. -/
def swapRow (A : Mat n) (i j k : Fin n) : Mat n :=
  fun x y => A x ((if x = i then Equiv.swap j k else Equiv.refl _) y)

theorem swap_admissible {A : Mat n} (ha : Admissible n A) (i j k : Fin n) :
    Admissible n (swapRow A i j k) := by
  refine ⟨fun x y => ha.1 x _, ?_⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  let f (x : Fin n) : Equiv.Perm (Fin n) := if x=i then Equiv.swap j k else Equiv.refl _
  have he : (x, f x y) = (u, f u v) := ha.2 h
  have hxu := congrArg Prod.fst he
  change x = u at hxu
  subst u
  exact Prod.ext rfl ((f x).injective (congrArg Prod.snd he))

theorem row_swap (A : Mat n) (i j k x : Fin n) :
    row (swapRow A i j k) x = row A x := by
  unfold row swapRow
  exact Equiv.sum_comp (if x = i then Equiv.swap j k else Equiv.refl _) (fun y => (A x y : ℤ))

theorem col_swap (A : Mat n) (i j k y : Fin n) :
    col (swapRow A i j k) y = col A y + ((A i (Equiv.swap j k y) : ℤ) - A i y) := by
  have h (x : Fin n) : (swapRow A i j k x y : ℤ) =
      A x y + (if x = i then ((A i (Equiv.swap j k y) : ℤ) - A i y) else 0) := by
    by_cases hx : x = i <;> simp [swapRow, hx]
  simp only [col, h, Finset.sum_add_distrib]
  simp

theorem swap_score (A : Mat n) (i j k : Fin n) (hjk : j ≠ k) :
    (score (swapRow A i j k) : ℤ) = score A +
      ((A i k : ℤ) - A i j) * (row A j - row A k) := by
  have h (y : Fin n) :
      ((A i (Equiv.swap j k y) : ℤ) - A i y) * row A y =
      (if y=j then ((A i k : ℤ) - A i j) * row A j else 0) +
      (if y=k then ((A i j : ℤ) - A i k) * row A k else 0) := by
    by_cases h1 : y=j
    · subst y; simp [hjk]
    by_cases h2 : y=k
    · subst y; simp [Ne.symm hjk]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
  simp only [score_sum, row_swap, col_swap, add_mul, Finset.sum_add_distrib, h]
  simp
  ring

end A368539Proof

namespace A368539Proof
open OMA.S_oeis_a368539
variable {n : ℕ} {A : Mat n}

theorem different (ha : Admissible n A) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    A i j ≠ A i k := by
  intro h
  have e : (i,j) = (i,k) := ha.2 h
  exact hjk (congrArg Prod.snd e)

/-- Exchanging a pair in any one row orders that row by the row sums. -/
theorem across (ha : Optimal n A) {j k : Fin n} (hr : row A j < row A k) (i : Fin n) :
    A i j < A i k := by
  have hjk : j ≠ k := by rintro rfl; exact lt_irrefl _ hr
  by_contra! h
  have hl := lt_of_le_of_ne h (Ne.symm (different ha.1 i hjk))
  have hneg : (A i k : ℤ) < A i j := by exact_mod_cast hl
  have hg := mul_pos_of_neg_of_neg (sub_neg.mpr hneg) (sub_neg.mpr hr)
  have hb : (score (swapRow A i j k) : ℤ) ≤ score A := by
    exact_mod_cast ha.2 _ (swap_admissible ha.1 i j k)
  rw [swap_score A i j k hjk] at hb
  omega

theorem col_lt (ha : Optimal n A) {j k : Fin n} (hr : row A j < row A k) :
    col A j < col A k := by
  apply Finset.sum_lt_sum
  · intro i _
    exact_mod_cast (across ha hr i).le
  · exact ⟨j,Finset.mem_univ _,by exact_mod_cast across ha hr j⟩

theorem admissible_trans (ha : Admissible n A) : Admissible n A.transpose := by
  refine ⟨fun i j => ha.1 j i, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have e : (j,i) = (l,k) := ha.2 h
  exact congrArg Prod.swap e

theorem score_trans (A : Mat n) : score A.transpose = score A := by
  have h : (score A.transpose : ℤ) = score A := by
    rw [score_sum, score_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm (row A i) (col A i))
  exact_mod_cast h

theorem optimal_trans (ha : Optimal n A) : Optimal n A.transpose := by
  refine ⟨admissible_trans ha.1, ?_⟩
  intro B hB
  have h := ha.2 B.transpose (admissible_trans hB)
  rwa [score_trans] at h ⊢

theorem down (ha : Optimal n A) {j k : Fin n} (hc : col A j < col A k) (i : Fin n) :
    A j i < A k i := across (optimal_trans ha) hc i

theorem row_lt (ha : Optimal n A) {j k : Fin n} (hc : col A j < col A k) :
    row A j < row A k := col_lt (optimal_trans ha) hc

theorem col_eq (ha : Optimal n A) {j k : Fin n} (hr : row A j = row A k) :
    col A j = col A k := by
  rcases lt_trichotomy (col A j) (col A k) with h | h | h
  · have := row_lt ha h; omega
  · exact h
  · have := row_lt ha h; omega

/-- Tied row sums would also tie the column sums. A score-preserving exchange breaks the latter tie. -/
theorem row_injective (ha : Optimal n A) : Function.Injective (row A) := by
  intro j k hr
  by_contra hjk
  let B : Mat n := swapRow A j j k
  have he : score B = score A := by
    have h := swap_score A j j k hjk
    rw [hr, sub_self, mul_zero, add_zero] at h
    exact_mod_cast h
  have ho : Optimal n B := ⟨swap_admissible ha.1 j j k, fun C hC => he.symm ▸ ha.2 C hC⟩
  have ht : row B j = row B k := by simp only [B, row_swap, hr]
  have hec := col_eq ho ht
  have hc := col_eq ha hr
  simp only [B, col_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at hec
  have hn := different ha.1 j hjk
  have eq : (A j j : ℤ) = A j k := by omega
  exact hn (by exact_mod_cast eq)

theorem diagonal_lt (ha : Optimal n A) {j k : Fin n} (h : row A j < row A k) :
    A j j < A k k := (across ha h j).trans (down ha (col_lt ha h) k)

theorem of_diagonal_lt (ha : Optimal n A) {j k : Fin n} (h : A j j < A k k) :
    row A j < row A k := by
  rcases lt_trichotomy (row A j) (row A k) with r | r | r
  · exact r
  · have hjk := row_injective ha r
    subst k; exact (lt_irrefl _ h).elim
  · exact (asymm h (diagonal_lt ha r)).elim

end A368539Proof

open A368539Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a368539.main := by
  intro n A σ hA hd
  constructor
  · intro i j k hjk
    exact across hA (of_diagonal_lt hA (hd hjk)) (σ i)
  · intro i j k hjk
    exact down hA (col_lt hA (of_diagonal_lt hA (hd hjk))) (σ i)
