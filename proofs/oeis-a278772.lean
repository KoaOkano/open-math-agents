import OMAStatements.S_oeis_a278772

/-!
Count suffixes of a binary array from each state of the statement's row scanner.
The integer vectors below are successive forward differences of its terminal
indicator. The eleventh difference is fixed by the transition and has zero
weight at the initial states. The ten preceding differences and the terminal
indicator give the numerator after eleven applications of the series identity.
-/

namespace BinaryArrayMistakes

open OMA.S_oeis_a278772 Finset

private abbrev Row := Fin 2 × Fin 2
private abbrev State := Row × Fin 4 × Fin 3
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
  #[0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0],
  #[0,0,0,1,0,3,2,3,0,0,0,0,0,0,1,2,1,2,1,2,0,0,0,0,1,0,2,1,2,1,1,1,0,0,0,0,1,0,3,2,3,0,0,0,0,0,0,0],
  #[2,0,6,6,6,3,1,3,0,0,0,0,3,0,8,6,8,1,0,1,0,0,0,0,3,1,8,5,8,0,0,0,0,0,0,0,5,3,6,3,6,0,0,0,0,0,0,0],
  #[14,4,22,12,22,1,0,1,0,0,0,0,17,10,17,7,17,0,0,0,0,0,0,0,10,17,10,7,10,0,0,0,0,0,0,0,15,22,4,1,4,0,0,0,0,0,0,0],
  #[49,49,31,11,31,0,0,0,0,0,0,0,44,61,15,4,15,0,0,0,0,0,0,0,34,61,5,4,5,0,0,0,0,0,0,0,22,49,1,0,1,0,0,0,0,0,0,0],
  #[98,171,21,5,21,0,0,0,0,0,0,0,65,141,6,1,6,0,0,0,0,0,0,0,60,95,1,1,1,0,0,0,0,0,0,0,16,51,0,0,0,0,0,0,0,0,0,0],
  #[117,287,7,1,7,0,0,0,0,0,0,0,57,167,1,0,1,0,0,0,0,0,0,0,56,78,0,0,0,0,0,0,0,0,0,0,6,28,0,0,0,0,0,0,0,0,0,0],
  #[85,273,1,0,1,0,0,0,0,0,0,0,29,113,0,0,0,0,0,0,0,0,0,0,29,36,0,0,0,0,0,0,0,0,0,0,1,8,0,0,0,0,0,0,0,0,0,0],
  #[37,157,0,0,0,0,0,0,0,0,0,0,8,45,0,0,0,0,0,0,0,0,0,0,8,9,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  #[9,55,0,0,0,0,0,0,0,0,0,0,1,10,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,11,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def basis (j : Fin 12) (s : State) : ℤ :=
  (table.getD j.val #[]).getD ((4 * code s.1 + s.2.1.val)*3+s.2.2.val) 0

private theorem base_eq : basis 0 = terminal := by
  have h : ∀ s : State, basis 0 s = terminal s := by decide +kernel
  exact funext h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private theorem next_eq (j : Fin 11) :
    advance (basis j.castSucc) = basis j.castSucc + basis j.succ := by
  have h : ∀ i : Fin 11, ∀ s : State,
      advance (basis i.castSucc) s = basis i.castSucc s + basis i.succ s := by decide +kernel
  exact funext (h j)

private theorem last_fixed : advance (basis 11) = basis 11 := by
  have h : ∀ s : State, advance (basis 11) s = basis 11 s := by decide +kernel
  exact funext h

private def scalar (j : Fin 12) (n : ℕ) : ℤ := first (run (basis j) n)

private theorem scalar_step (j : Fin 11) (n : ℕ) :
    scalar j.castSucc (n+1) = scalar j.castSucc n + scalar j.succ n := by
  simp only [scalar, ← run_step, next_eq, run_add, first_add]

private theorem last_zero (n : ℕ) : scalar 11 n = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change first (run (basis 11) (n+1)) = 0
    rwa [← run_step, last_fixed]


private def moments : Fin 11 → ℕ := ![0,2,16,63,147,215,202,122,46,10,1]

private theorem initial_values (j : Fin 11) : scalar j.castSucc 0 = (moments j : ℤ) := by
  have h : ∀ i : Fin 11, scalar i.castSucc 0 = (moments i : ℤ) := by decide +kernel
  exact h j

open PowerSeries

private def G (j : Fin 12) : PowerSeries ℚ := mk (fun n => (scalar j n : ℚ))
private def A : PowerSeries ℚ := mk (fun n => if n = 0 then (0 : ℚ) else a n)

private theorem array_series : A = G 0 * X := by
  ext n
  cases n with
  | zero => simp [A]
  | succ n =>
    simp only [A, coeff_mk, Nat.succ_ne_zero, if_false, coeff_succ_mul_X, G]
    have h : (a (n+1) : ℤ) = scalar 0 n := by rw [scalar, base_eq, total_count]
    exact_mod_cast h

private theorem G_step (j : Fin 11) :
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

private theorem G_last : G 11 = 0 := by
  ext n
  simp [G, last_zero]

private theorem generating :
    A * (1-X)^11 = X^2*(2-2*X+7*X^2-14*X^3+12*X^4-5*X^5+X^6) := by
  rw [array_series]
  have h0 := G_step (0 : Fin 11)
  change G 0 * (1-X) = C (0 : ℚ) + G 1 * X at h0
  have h1 := G_step (1 : Fin 11)
  change G 1 * (1-X) = C (2 : ℚ) + G 2 * X at h1
  have h2 := G_step (2 : Fin 11)
  change G 2 * (1-X) = C (16 : ℚ) + G 3 * X at h2
  have h3 := G_step (3 : Fin 11)
  change G 3 * (1-X) = C (63 : ℚ) + G 4 * X at h3
  have h4 := G_step (4 : Fin 11)
  change G 4 * (1-X) = C (147 : ℚ) + G 5 * X at h4
  have h5 := G_step (5 : Fin 11)
  change G 5 * (1-X) = C (215 : ℚ) + G 6 * X at h5
  have h6 := G_step (6 : Fin 11)
  change G 6 * (1-X) = C (202 : ℚ) + G 7 * X at h6
  have h7 := G_step (7 : Fin 11)
  change G 7 * (1-X) = C (122 : ℚ) + G 8 * X at h7
  have h8 := G_step (8 : Fin 11)
  change G 8 * (1-X) = C (46 : ℚ) + G 9 * X at h8
  have h9 := G_step (9 : Fin 11)
  change G 9 * (1-X) = C (10 : ℚ) + G 10 * X at h9
  have h10 := G_step (10 : Fin 11)
  change G 10 * (1-X) = C (1 : ℚ) + G 11 * X at h10
  rw [G_last] at h10
  norm_num [map_ofNat] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linear_combination
    X*(1-X)^10*h0 +
    X^2*(1-X)^9*h1 +
    X^3*(1-X)^8*h2 +
    X^4*(1-X)^7*h3 +
    X^5*(1-X)^6*h4 +
    X^6*(1-X)^5*h5 +
    X^7*(1-X)^4*h6 +
    X^8*(1-X)^3*h7 +
    X^9*(1-X)^2*h8 +
    X^10*(1-X)^1*h9 +
    X^11*h10


private theorem expanded :
    A - (11 : ℕ) • (A*X^1) + (55 : ℕ) • (A*X^2)
      - (165 : ℕ) • (A*X^3) + (330 : ℕ) • (A*X^4) - (462 : ℕ) • (A*X^5)
      + (462 : ℕ) • (A*X^6) - (330 : ℕ) • (A*X^7) + (165 : ℕ) • (A*X^8)
      - (55 : ℕ) • (A*X^9) + (11 : ℕ) • (A*X^10) - A*X^11 =
      (2 : ℕ) • ((X^2 : PowerSeries ℚ)) - (2 : ℕ) • (X^3) + (7 : ℕ) • (X^4) - (14 : ℕ) • (X^5) + (12 : ℕ) • (X^6) - (5 : ℕ) • (X^7) + X^8 := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination generating

private theorem backward (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 11*(a (n-1) : ℤ) - 55*(a (n-2) : ℤ) + 165*(a (n-3) : ℤ)
      - 330*(a (n-4) : ℤ) + 462*(a (n-5) : ℤ) - 462*(a (n-6) : ℤ)
      + 330*(a (n-7) : ℤ) - 165*(a (n-8) : ℤ) + 55*(a (n-9) : ℤ)
      - 11*(a (n-10) : ℤ) + (a (n-11) : ℤ) := by
  have h := congrArg (coeff (R := ℚ) n) expanded
  simp only [map_add, map_sub, map_nsmul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk] at h
  simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero] at h
  have q : (a n : ℚ) = 11*(a (n-1) : ℚ) - 55*(a (n-2) : ℚ) + 165*(a (n-3) : ℚ)
      - 330*(a (n-4) : ℚ) + 462*(a (n-5) : ℚ) - 462*(a (n-6) : ℚ)
      + 330*(a (n-7) : ℚ) - 165*(a (n-8) : ℚ) + 55*(a (n-9) : ℚ)
      - 11*(a (n-10) : ℚ) + (a (n-11) : ℚ) := by linarith only [h]
  exact_mod_cast q

theorem result : type_of% @OMA.S_oeis_a278772.main := ⟨generating, backward⟩

end BinaryArrayMistakes


theorem OMA.solution : type_of% @OMA.S_oeis_a278772.main := BinaryArrayMistakes.result
