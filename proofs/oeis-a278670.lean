import OMAStatements.S_oeis_a278670

/-!
Count suffixes of a binary array from each state of the statement's row scanner.
The integer vectors below are successive forward differences of its terminal
indicator. The seventh difference is fixed by the transition and has zero
weight at the initial states. The six preceding differences and the terminal
indicator give the numerator after seven applications of the series identity.
-/

namespace BinaryArraysOneMistake

open OMA.S_oeis_a278670 Finset

private abbrev Row := Fin 2 × Fin 2
private abbrev State := Row × Fin 3 × Fin 3
private abbrev Vector := State → ℤ

private def follow (s : State) (r : Row) : State :=
  (r, inc s.2.1 (decide (code r < code s.1)), cmp s.2.2 r.1 r.2)

private def enter (r : Row) : State := (r, 0, cmp 0 r.1 r.2)

private def terminal (s : State) : ℤ :=
  if ok s.1.1 s.1.2 s.2.1 s.2.2 [] then 1 else 0

private def advance (v : Vector) (s : State) : ℤ := ∑ r : Row, v (follow s r)
private def first (v : Vector) : ℤ := ∑ r : Row, v (enter r)

private def run (v : Vector) : ℕ → Vector
  | 0 => v
  | n+1 => advance (run v n)

private theorem run_step (v : Vector) (n : ℕ) : run (advance v) n = run v (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg advance ih

private theorem advance_add (u v : Vector) : advance (u+v) = advance u + advance v := by
  funext s
  simp [advance, sum_add_distrib]

private theorem run_add (u v : Vector) (n : ℕ) : run (u+v) n = run u n + run v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, advance_add]; rfl

private theorem first_add (u v : Vector) : first (u+v) = first u + first v := by
  simp [first, sum_add_distrib]

private def tally (n : ℕ) (p : List Row → Bool) : ℤ :=
  ∑ w : Fin n → Row, if p (List.ofFn w) then 1 else 0

private theorem tally_cons (n : ℕ) (p : List Row → Bool) :
    tally (n+1) p = ∑ r : Row, tally n (fun w => p (r :: w)) := by
  unfold tally
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Row)
  calc
    _ = ∑ z : Row × (Fin n → Row), (if p (List.ofFn (e z)) then (1 : ℤ) else 0) :=
      (Equiv.sum_comp e (fun w => if p (List.ofFn w) then (1 : ℤ) else 0)).symm
    _ = ∑ r : Row, ∑ w : Fin n → Row,
          (if p (List.ofFn (Fin.cons r w)) then (1 : ℤ) else 0) :=
      Fintype.sum_prod_type (fun z : Row × (Fin n → Row) =>
        if p (List.ofFn (e z)) then (1 : ℤ) else 0)
    _ = _ := by simp only [List.ofFn_cons]

private def accepts (s : State) : List Row → Bool := ok s.1.1 s.1.2 s.2.1 s.2.2

private theorem suffix_count (n : ℕ) (s : State) :
    tally n (accepts s) = run terminal n s := by
  induction n generalizing s with
  | zero => simp [tally, accepts, terminal, run]
  | succ n ih =>
    rw [tally_cons]
    change (∑ r : Row, tally n (accepts (follow s r))) = _
    simp only [ih, run, advance]

private theorem total_count (n : ℕ) : (a (n+1) : ℤ) = first (run terminal n) := by
  have h : (a (n+1) : ℤ) = tally (n+1) valid := by
    unfold a tally
    rw [Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro w _
    split <;> simp_all
  rw [h, tally_cons]
  change (∑ r : Row, tally n (accepts (enter r))) = _
  simp only [suffix_count, first]

private def table : Array (Array ℤ) := #[
  #[0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0],
  #[1,0,3,2,3,0,0,0,0,2,1,2,1,2,0,0,0,0,1,2,1,1,1,0,0,0,0,2,3,0,0,0,0,0,0,0],
  #[6,6,3,1,3,0,0,0,0,6,8,1,0,1,0,0,0,0,5,8,0,0,0,0,0,0,0,3,6,0,0,0,0,0,0,0],
  #[12,22,1,0,1,0,0,0,0,7,17,0,0,0,0,0,0,0,7,10,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0],
  #[11,31,0,0,0,0,0,0,0,4,15,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  #[5,21,0,0,0,0,0,0,0,1,6,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,7,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def basis (j : Fin 8) (s : State) : ℤ :=
  (table.getD j.val #[]).getD ((3 * code s.1 + s.2.1.val)*3+s.2.2.val) 0

private theorem base_eq : basis 0 = terminal := by
  have h : ∀ s : State, basis 0 s = terminal s := by decide +kernel
  exact funext h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private theorem next_eq (j : Fin 7) :
    advance (basis j.castSucc) = basis j.castSucc + basis j.succ := by
  have h : ∀ i : Fin 7, ∀ s : State,
      advance (basis i.castSucc) s = basis i.castSucc s + basis i.succ s := by decide +kernel
  exact funext (h j)

private theorem last_fixed : advance (basis 7) = basis 7 := by
  have h : ∀ s : State, advance (basis 7) s = basis 7 s := by decide +kernel
  exact funext h

private def scalar (j : Fin 8) (n : ℕ) : ℤ := first (run (basis j) n)

private theorem scalar_step (j : Fin 7) (n : ℕ) :
    scalar j.castSucc (n+1) = scalar j.castSucc n + scalar j.succ n := by
  simp only [scalar, ← run_step, next_eq, run_add, first_add]

private theorem last_zero (n : ℕ) : scalar 7 n = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change first (run (basis 7) (n+1)) = 0
    rwa [← run_step, last_fixed]


private def moments : Fin 7 → ℕ := ![1,7,18,23,16,6,1]

private theorem initial_values (j : Fin 7) : scalar j.castSucc 0 = (moments j : ℤ) := by
  have h : ∀ i : Fin 7, scalar i.castSucc 0 = (moments i : ℤ) := by decide +kernel
  exact h j

open PowerSeries

private def G (j : Fin 8) : PowerSeries ℚ := mk (fun n => (scalar j n : ℚ))
private def A : PowerSeries ℚ := mk (fun n => if n = 0 then (0 : ℚ) else a n)

private theorem array_series : A = G 0 * X := by
  ext n
  cases n with
  | zero => simp [A]
  | succ n =>
    simp only [A, coeff_mk, Nat.succ_ne_zero, if_false, coeff_succ_mul_X, G]
    have h : (a (n+1) : ℤ) = scalar 0 n := by rw [scalar, base_eq, total_count]
    exact_mod_cast h

private theorem G_step (j : Fin 7) :
    G j.castSucc * (1-X) = C (moments j : ℚ) + G j.succ * X := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero =>
    simp [G, initial_values]
  | succ n =>
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_succ_C, zero_add, G, coeff_mk]
    rw [scalar_step]
    push_cast
    ring

private theorem G_last : G 7 = 0 := by
  ext n
  simp [G, last_zero]

private theorem generating :
    A * (1-X)^7 = X*(1+X-2*X^2+X^3) := by
  rw [array_series]
  have h0 := G_step (0 : Fin 7)
  change G 0 * (1-X) = C (1 : ℚ) + G 1 * X at h0
  have h1 := G_step (1 : Fin 7)
  change G 1 * (1-X) = C (7 : ℚ) + G 2 * X at h1
  have h2 := G_step (2 : Fin 7)
  change G 2 * (1-X) = C (18 : ℚ) + G 3 * X at h2
  have h3 := G_step (3 : Fin 7)
  change G 3 * (1-X) = C (23 : ℚ) + G 4 * X at h3
  have h4 := G_step (4 : Fin 7)
  change G 4 * (1-X) = C (16 : ℚ) + G 5 * X at h4
  have h5 := G_step (5 : Fin 7)
  change G 5 * (1-X) = C (6 : ℚ) + G 6 * X at h5
  have h6 := G_step (6 : Fin 7)
  change G 6 * (1-X) = C (1 : ℚ) + G 7 * X at h6
  rw [G_last] at h6
  norm_num [map_ofNat] at h0 h1 h2 h3 h4 h5 h6
  linear_combination
    X*(1-X)^6*h0 + X^2*(1-X)^5*h1 + X^3*(1-X)^4*h2 + X^4*(1-X)^3*h3 +
    X^5*(1-X)^2*h4 + X^6*(1-X)*h5 + X^7*h6

private theorem expanded :
    A - (7 : ℕ) • (A*X^1) + (21 : ℕ) • (A*X^2) - (35 : ℕ) • (A*X^3)
      + (35 : ℕ) • (A*X^4) - (21 : ℕ) • (A*X^5) + (7 : ℕ) • (A*X^6) - A*X^7 =
      (X^1 : PowerSeries ℚ) + X^2 - (2 : ℕ) • (X^3) + X^4 := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination generating

private theorem backward (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 7*(a (n-1) : ℤ) - 21*(a (n-2) : ℤ) + 35*(a (n-3) : ℤ)
      - 35*(a (n-4) : ℤ) + 21*(a (n-5) : ℤ) - 7*(a (n-6) : ℤ) + (a (n-7) : ℤ) := by
  have h := congrArg (coeff (R := ℚ) n) expanded
  simp only [map_add, map_sub, map_nsmul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk] at h
  simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero] at h
  have q : (a n : ℚ) = 7*(a (n-1) : ℚ) - 21*(a (n-2) : ℚ) + 35*(a (n-3) : ℚ)
      - 35*(a (n-4) : ℚ) + 21*(a (n-5) : ℚ) - 7*(a (n-6) : ℚ) + (a (n-7) : ℚ) := by
    linarith only [h]
  exact_mod_cast q

theorem result : type_of% @OMA.S_oeis_a278670.main := ⟨generating, backward⟩

end BinaryArraysOneMistake

theorem OMA.solution : type_of% @OMA.S_oeis_a278670.main := BinaryArraysOneMistake.result
