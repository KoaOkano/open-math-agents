import OMAStatements.S_mo_385747
import Mathlib

/-!
A finite-range result for the digital rivers of the 1999 British Informatics
Olympiad. Willie Wong's constriction argument and Max Alekseyev's finite
trajectories cover starting values through 10^11111 in their answers to
MathOverflow 385747. We use one more decimal block and verify the resulting
offset trajectories to cover every starting value through 10^(10^10000).
The unrestricted question is reduced to larger starting values.
-/

namespace OMA.R_mo_385747_R1

open OMA.S_mo_385747

private theorem ds_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne'))
    (List.le_sum_of_mem (List.getLast_mem hne))

private theorem ds_bound {d n : ℕ} (hn : n < 10 ^ d) : (Nat.digits 10 n).sum ≤ 9 * d := by
  have aux : ∀ l : List ℕ, (∀ a ∈ l, a < 10) → l.sum ≤ 9 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have h₀ := h a (by simp)
      have h₁ := ih (fun t ht => h t (by simp [ht]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (aux _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h)).trans
    (Nat.mul_le_mul_left _ ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn))

private theorem ds_block {d x : ℕ} (hx : x < 10 ^ d) : (Nat.digits 10 (10^d + x)).sum = 1 + (Nat.digits 10 x).sum := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx)
  have h := Nat.digits_append_zeroes_append_digits (n := x) (m := 1) (k := k)
    (by decide : 1 < 10) (by decide)
  rw [← hk, mul_one, Nat.add_comm x] at h
  rw [← h, Nat.digits_of_lt 10 1 (by decide) (by decide)]
  simp [Nat.add_comm]

/-- Every positive starting value up through the double-exponential bound meets a main river. -/
theorem finite_range {a n : ℕ} (ha : 6 ≤ a) (ha' : a ≤ 10000) (hn : 0 < n)
    (h : n ≤ 10^(10^a : ℕ)) :
    ∃ m ∈ ({1, 3, 9} : Finset ℕ), ∃ i j : ℕ, f^[i] n = f^[j] m := by
  let ds (x : ℕ) := (Nat.digits 10 x).sum
  let advance (c x : ℕ) := x + c + ds x
  let Reaches (c x y : ℕ) : Prop := ∃ i : ℕ, (advance c)^[i] x = y
  let checkpointOffset (x : ℕ) : ℕ := if x % 9 = 0 then 42 else if x % 3 = 0 then 120 else 811
  have rfl_reaches (c x : ℕ) : Reaches c x x := ⟨0, rfl⟩

  have step_reaches (c x : ℕ) : Reaches c x (advance c x) := ⟨1, rfl⟩

  have trans_reaches {c x y z : ℕ} (h : Reaches c x y) (k : Reaches c y z) :
      Reaches c x z := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := k
    exact ⟨j+i, by rwa [Function.iterate_add_apply, hi]⟩

  let rec cross (c d x : ℕ) (hx : x ≤ 10 ^ d) (hpos : 0 < x ∨ 0 < c) :
      ∃ u ≤ c + 9 * d, Reaches c x (10 ^ d + u) := by
    rcases eq_or_lt_of_le hx with he | hlt
    · exact ⟨0, Nat.zero_le _, by simpa [he] using rfl_reaches c x⟩
    have hds : ds x ≤ 9 * d := ds_bound hlt
    have hinc : x < advance c x := by
      rcases hpos with h | h
      · have hh : 0 < ds x := ds_pos h; dsimp only [advance]; omega
      · dsimp only [advance]; omega
    by_cases h : 10 ^ d ≤ advance c x
    · refine ⟨advance c x - 10 ^ d, ?_, ?_⟩
      · dsimp only [advance]; omega
      · simpa [Nat.add_sub_of_le h] using step_reaches c x
    · obtain ⟨u, hu, hr⟩ := cross c d (advance c x) (by omega) (Or.inl (by omega))
      exact ⟨u, hu, trans_reaches (step_reaches c x) hr⟩
  termination_by 10 ^ d - x
  decreasing_by
    dsimp only [advance, ds] at hinc h
    omega

  have lift_reaches {c d x y : ℕ} (h : Reaches (c+1) x y) (hy : y < 10 ^ d) :
      Reaches c (10 ^ d + x) (10 ^ d + y) := by
    obtain ⟨i, rfl⟩ := h
    refine ⟨i, ?_⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at hy ⊢
      have hprev : (advance (c+1))^[i] x < 10 ^ d := by
        change (advance (c+1))^[i] x + (c+1) + ds _ < _ at hy
        omega
      rw [ih hprev, Function.iterate_succ_apply']
      change 10 ^ d + _ + c + ds (10 ^ d + (advance (c+1))^[i] x) = _
      have hblock : ds (10^d+(advance (c+1))^[i] x) = 1 + ds ((advance (c+1))^[i] x) := ds_block hprev
      rw [hblock]
      change _ = 10^d + ((advance (c+1))^[i] x + (c+1) + ds _)
      omega

  -- Each entry gives the number of steps to a common checkpoint from its offset.
  let steps : List ℕ :=
    [11, 54, 51, 10, 52, 53, 4, 50, 55, 9, 54, 51, 10, 52, 53, 3,
     50, 49, 9, 54, 51, 8, 52, 53, 2, 50, 49, 7, 48, 51, 8, 52,
     53, 1, 50, 49, 7, 48, 51, 6, 52, 47, 0, 50, 49, 5, 48, 51]

  have small_orbits (t : Fin 48) :
      (advance 3)^[steps[t.val]!] t.val = checkpointOffset (3 + t.val) := by
    revert t
    dsimp only [steps, advance, ds, checkpointOffset]
    decide +kernel

  have offset_mod {a b : ℕ} (h : a ≡ b [MOD 9]) :
      checkpointOffset a = checkpointOffset b := by
    unfold Nat.ModEq at h
    dsimp only [checkpointOffset]
    split_ifs <;> omega

  have offset_step (n : ℕ) : checkpointOffset (advance 0 n) = checkpointOffset n := by
    have h := Nat.modEq_nine_digits_sum n
    unfold Nat.ModEq at h
    dsimp only [checkpointOffset, advance, ds]
    split_ifs <;> omega

  have offset_reaches {n y : ℕ} (r : Reaches 0 n y) :
      checkpointOffset y = checkpointOffset n := by
    obtain ⟨i, rfl⟩ := r
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', offset_step, ih]

  have pow_ten_mod (d : ℕ) : (10 : ℕ)^d ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow d

  -- Pass three sparse decimal blocks to identify the common checkpoint.
  have three_blocks (e b n : ℕ) (hn : 0 < n) (hn' : n ≤ 10^e)
      (h₁ : 9*e ≤ 10^b) (h₂ : 1+9*b ≤ 10^5)
      (h₃ : 100811 < 10^b) (h₄ : 10^b + 100811 < 10^e) :
      Reaches 0 n (10^e + (10^b + (10^5 + checkpointOffset n))) := by
    obtain ⟨u, hu, ru⟩ := cross 0 e n hn' (Or.inl hn)
    obtain ⟨v, hv, rv⟩ := cross 1 b u (by omega) (Or.inr (by decide))
    obtain ⟨t, ht, rt⟩ := cross 2 5 v (by omega) (Or.inr (by decide))
    let z := checkpointOffset (3+t)
    have hz : z ≤ 811 := by dsimp only [z, checkpointOffset]; split_ifs <;> decide
    have H : Reaches 3 t z := ⟨_, small_orbits ⟨t, by omega⟩⟩
    have HR := trans_reaches ru (lift_reaches
      (trans_reaches rv (lift_reaches
        (trans_reaches rt (lift_reaches H (by omega : z < 10^5)))
        (by omega : 10^5 + z < 10^b)))
      (by omega : 10^b + (10^5 + z) < 10^e))
    have hm : 10^e + (10^b + (10^5 + z)) ≡ 3 + z [MOD 9] :=
      by simpa only [← Nat.add_assoc] using
          (pow_ten_mod e).add ((pow_ten_mod b).add ((pow_ten_mod 5).add_right z))
    have hz' : checkpointOffset (3+z) = z := by
      have cases_z : z = 42 ∨ z = 120 ∨ z = 811 := by
        dsimp only [z, checkpointOffset]; split_ifs <;> simp
      rcases cases_z with h | h | h <;> rw [h] <;> decide
    have heq : checkpointOffset n = z :=
      (offset_reaches HR).symm.trans ((offset_mod hm).trans hz')
    rwa [heq]

  have below_cutoff (a : ℕ) (ha : 6 ≤ a) (ha' : a ≤ 10000)
      (n : ℕ) (hn : 0 < n) (h : n ≤ 10^(10^a : ℕ)) :
      Reaches 0 n (10^(10^a : ℕ) + (10^(a+2) + (10^5 + checkpointOffset n))) := by
    refine three_blocks (10^a) (a+2) n hn h ?_ ?_ ?_ ?_
    · rw [pow_add]
      exact (Nat.mul_comm 9 _).le.trans (Nat.mul_le_mul_left _ (by decide : 9 ≤ 100))
    · omega
    · exact lt_of_lt_of_le (by decide : 100811 < (10 : ℕ)^6)
        (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 6 ≤ a+2))
    · have hbig : 100811 < (10 : ℕ)^(a+2) := lt_of_lt_of_le
        (by decide : 100811 < (10 : ℕ)^6) (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ a+2))
      have he : a+3 ≤ (10 : ℕ)^a := le_trans (by omega : a+3 ≤ 10^5)
        (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ a))
      calc
        10^(a+2) + 100811 < (10 : ℕ)^(a+2) + 10^(a+2) := Nat.add_lt_add_left hbig _
        _ ≤ 10^(a+2) * 10 := by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by decide)
        _ = 10^(a+3) := (pow_succ (10 : ℕ) (a+2)).symm
        _ ≤ 10^(10^a : ℕ) := Nat.pow_le_pow_right (by decide) he

  have small_seed_le (a : ℕ) : 9 ≤ 10^(10^a : ℕ) :=
    (show 9 ≤ (10 : ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.one_le_pow a 10 (by decide)))

  obtain ⟨i, hi⟩ := below_cutoff a ha ha' n hn h
  obtain ⟨m, hm, heq⟩ : ∃ m ∈ ({1, 3, 9} : Finset ℕ), checkpointOffset m = checkpointOffset n := by
    by_cases h₉ : n % 9 = 0
    · exact ⟨9, by decide, by simp [checkpointOffset, h₉]⟩
    by_cases h₃ : n % 3 = 0
    · exact ⟨3, by decide, by simp [checkpointOffset, h₉, h₃]⟩
    · exact ⟨1, by decide, by simp [checkpointOffset, h₉, h₃]⟩
  have hm' : m = 1 ∨ m = 3 ∨ m = 9 := by simpa using hm
  have hmpos : 0 < m := by omega
  have hmc := (show m ≤ 9 by omega).trans (small_seed_le a)
  obtain ⟨j, hj⟩ := below_cutoff a ha ha' m hmpos hmc
  rw [heq] at hj
  refine ⟨m, hm, i, j, ?_⟩
  have hf : advance 0 = f := rfl
  rw [← hf]
  exact hi.trans hj.symm

/-- Descent to a smaller positive river for starts outside the multiple-of-three class. -/
def H1 : Prop := ∀ n : ℕ, 10 ^ (10 ^ 10000 : ℕ) < n → ¬ 3 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

/-- Descent to a smaller positive river for multiples of three. -/
def H2 : Prop := ∀ n : ℕ, 10 ^ (10 ^ 10000 : ℕ) < n → 3 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

theorem main : H1 → H2 → type_of% @OMA.S_mo_385747.main := by
  intro coprime_tail divisible_tail n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases le_or_gt n (10 ^ (10 ^ 10000 : ℕ)) with h | h
    · exact finite_range (a := 10000) (by decide) (by decide) hn h
    · obtain ⟨m, hm, hmn, i, j, hmeet⟩ :=
        (em (3 ∣ n)).elim (divisible_tail n h) (coprime_tail n h)
      obtain ⟨s, hs, k, l, hk⟩ := ih m hmn hm
      refine ⟨s, hs, k+i, j+l, ?_⟩
      rw [Function.iterate_add_apply, hmeet, ← Function.iterate_add_apply, Nat.add_comm k j,
        Function.iterate_add_apply, hk, Function.iterate_add_apply]

end OMA.R_mo_385747_R1
