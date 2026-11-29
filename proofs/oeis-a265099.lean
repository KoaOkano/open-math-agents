import OMAStatements.S_oeis_a265099
import Mathlib

/-!
For a chosen sequence of halving gaps between odd steps, the numerator of the
additive residue is obtained by an affine recursion. We choose gaps of one or
two so successive residue increments stay between one quarter and one half.
A congruence modulo a power of three then realizes the chosen gaps in a finite
trajectory ending at one. The sequence and conjecture are due to Michel Lagneau.
-/

open OMA.S_oeis_a265099

private inductive Trajectory : ℕ → ℕ → ℕ → Prop
  | stop : Trajectory 1 0 0
  | double {k h b : ℕ} : Trajectory k h b → Trajectory (2 * k) (h + 1) b
  | triple {k h b : ℕ} : 1 < k → k % 2 = 1 →
      Trajectory (3 * k + 1) h b → Trajectory k h (b + 1)

private def evenCount (k t : ℕ) : ℕ :=
  ((List.range t).filter (fun i => (collatzStep^[i] k) % 2 = 0)).length

private structure FirstArrival (k t h : ℕ) : Prop where
  arrives : (collatzStep^[t] k) = 1
  earlier : ∀ u < t, (collatzStep^[u] k) ≠ 1
  count : evenCount k t = h

private theorem prepend_arrival {k next t h : ℕ} (start : k ≠ 1)
    (step : collatzStep k = next) (tail : FirstArrival next t h) :
    FirstArrival k (t + 1) (h + if k % 2 = 0 then 1 else 0) := by
  refine ⟨by simpa only [Function.iterate_succ_apply, step] using tail.arrives, ?_, ?_⟩
  · intro u hu
    cases u with
    | zero => simpa using start
    | succ u =>
      rw [Function.iterate_succ_apply, step]
      exact tail.earlier u (by omega)
  · have eq := tail.count
    unfold evenCount at eq ⊢
    by_cases parity : k % 2 = 0 <;>
      simp [List.range_succ_eq_map, List.filter_map, Function.comp_def,
        Function.iterate_succ_apply, step, parity, eq]

private theorem trajectory_arrival {k h b : ℕ} (path : Trajectory k h b) :
    FirstArrival k (h + b) h := by
  induction path with
  | stop => exact ⟨rfl, by omega, rfl⟩
  | @double k h b path ih =>
    have parity : (2 * k) % 2 = 0 := by omega
    have step : collatzStep (2 * k) = k := by simp [collatzStep, parity]
    simpa [parity, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      prepend_arrival (by omega : 2 * k ≠ 1) step ih
  | @triple k h b big odd path ih =>
    have parity : k % 2 ≠ 0 := by omega
    have step : collatzStep k = 3 * k + 1 := by simp [collatzStep, parity]
    simpa [parity, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      prepend_arrival (by omega : k ≠ 1) step ih

private theorem trajectory_counts {k h b : ℕ} (path : Trajectory k h b) :
    halvings k = h ∧ triplings k = b := by
  have stats := trajectory_arrival path
  have arrive : steps k = h + b := by
    unfold steps
    let times : Set ℕ := {t | (collatzStep^[t] k) = 1}
    change sInf times = h + b
    have hit : h + b ∈ times := stats.arrives
    apply le_antisymm (Nat.sInf_le hit)
    by_contra! shorter
    exact stats.earlier _ shorter (Nat.sInf_mem ⟨_, hit⟩)
  have half : halvings k = h := by
    unfold halvings
    rw [arrive]
    exact stats.count
  exact ⟨half, by unfold triplings; rw [arrive, half]; omega⟩

private theorem add_halvings {k h b : ℕ} (g : ℕ) (path : Trajectory k h b) :
    Trajectory (2 ^ g * k) (g + h) b := by
  induction g with
  | zero => simpa using path
  | succ g ih =>
    rw [show g + 1 + h = g + h + 1 by omega]
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm] using
      Trajectory.double ih

/-- The residue numerator for the gaps before the successive odd steps. -/
private def residueNumerator : List ℕ → ℕ
  | [] => 0
  | g :: gs => 2 ^ g * (3 ^ gs.length + residueNumerator gs)

private theorem residue_append (gs : List ℕ) (g : ℕ) :
    residueNumerator (gs ++ [g]) =
      3 * residueNumerator gs + 2 ^ (gs.sum + g) := by
  induction gs with
  | nil => simp [residueNumerator]
  | cons h gs ih =>
    simp only [List.cons_append, residueNumerator, List.length_append, List.length_singleton,
      pow_succ, ih, List.sum_cons]
    rw [show h + gs.sum + g = h + (gs.sum + g) by omega, pow_add]
    ring

private def nextGap (gs : List ℕ) : ℕ :=
  if 8 * 2 ^ gs.sum ≤ 3 * 3 ^ gs.length then 2 else 1

private def gaps : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => gaps j ++ [nextGap (gaps j)]

private theorem positive_gap (gs : List ℕ) : 0 < nextGap gs := by
  unfold nextGap
  split <;> decide

private theorem gaps_nonempty (j : ℕ) : gaps j ≠ [] := by
  cases j <;> simp [gaps]

private theorem after_first_positive (j : ℕ) : ∀ g ∈ (gaps j).tail, 0 < g := by
  induction j with
  | zero => simp [gaps]
  | succ j ih =>
    have hn := gaps_nonempty j
    rw [gaps, List.tail_append_of_ne_nil hn]
    intro g h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih g h
    · exact positive_gap _

private theorem weight_bounds (j : ℕ) :
    3 ^ (gaps j).length ≤ 4 * 2 ^ (gaps j).sum ∧
    2 * 2 ^ (gaps j).sum ≤ 3 ^ (gaps j).length := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    obtain ⟨left, right⟩ := ih
    rw [gaps]
    simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton,
      pow_succ, pow_add, nextGap]
    split <;> norm_num <;> omega

private theorem grows_by_quarter (j : ℕ) :
    (j + 1) * 3 ^ (gaps j).length ≤ 4 * residueNumerator (gaps j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have den : 3 ^ (gaps (j + 1)).length = 3 * 3 ^ (gaps j).length := by
      simp only [gaps, List.length_append, List.length_singleton, pow_succ, mul_comm]
    have addTerm : residueNumerator (gaps (j + 1)) =
        3 * residueNumerator (gaps j) + 2 ^ (gaps (j + 1)).sum := by
      rw [gaps, residue_append, List.sum_append, List.sum_singleton]
    calc
      _ = 3 * ((j + 1) * 3 ^ (gaps j).length) + 3 ^ (gaps (j + 1)).length := by
        rw [den]
        ring
      _ ≤ 3 * (4 * residueNumerator (gaps j)) + 4 * 2 ^ (gaps (j + 1)).sum :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (weight_bounds (j + 1)).1
      _ = _ := by rw [addTerm]; ring

private theorem every_floor (n : ℕ) :
    ∃ j : ℕ, residueNumerator (gaps j) / 3 ^ (gaps j).length = n := by
  let hits : ℕ → Prop := fun j => n * 3 ^ (gaps j).length ≤ residueNumerator (gaps j)
  have someHit : ∃ j, hits j := by
    use 4 * n
    unfold hits
    have lower := grows_by_quarter (4 * n)
    have scaled := Nat.mul_le_mul_right (3 ^ (gaps (4 * n)).length)
      (Nat.le_succ (4 * n))
    rw [Nat.succ_eq_add_one, mul_assoc] at scaled
    omega
  let j := Nat.find someHit
  have lo : n * 3 ^ (gaps j).length ≤ residueNumerator (gaps j) := Nat.find_spec someHit
  refine ⟨j, ?_⟩
  have pos : 0 < (3 : ℕ) ^ (gaps j).length := by positivity
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    cases hj : j with
    | zero =>
      rw [gaps]
      simp only [residueNumerator, List.length_singleton, List.length_nil, pow_zero, pow_one,
        Nat.mul_one, Nat.add_zero]
      omega
    | succ k =>
      have before : ¬ hits k := Nat.find_min someHit (by omega : k < Nat.find someHit)
      have lt : residueNumerator (gaps k) < n * 3 ^ (gaps k).length := Nat.lt_of_not_ge before
      have scaled := Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 3)
      have weight := (weight_bounds (k + 1)).2
      have den : 3 ^ (gaps (k + 1)).length = 3 * 3 ^ (gaps k).length := by
        simp only [gaps, List.length_append, List.length_singleton, pow_succ, mul_comm]
      have addTerm : residueNumerator (gaps (k + 1)) =
          3 * residueNumerator (gaps k) + 2 ^ (gaps (k + 1)).sum := by
        rw [gaps, residue_append, List.sum_append, List.sum_singleton]
      rw [addTerm, Nat.succ_eq_add_one, Nat.add_mul, one_mul]
      have commute : n * 3 ^ (gaps (k + 1)).length = 3 * (n * 3 ^ (gaps k).length) := by
        rw [den]
        ring
      rw [commute]
      omega
  · exact (Nat.le_div_iff_mul_le pos).mpr lo

private theorem two_power_avoids_three (e : ℕ) : ¬ 3 ∣ (2 : ℕ) ^ e := by
  intro h
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)

private theorem add_mod_multiple (a m b : ℕ) : a + m * b ≡ a [MOD m] := by
  have multiple : m ∣ m * b := ⟨b, rfl⟩
  simpa only [add_zero] using (Nat.ModEq.refl a).add multiple.modEq_zero_nat

/-- Raising the exponent by this period changes the next ternary digit. -/
private theorem period_coefficient (b : ℕ) :
    ∃ c : ℕ, c % 3 = 1 ∧ (2 : ℕ) ^ (2 * 3 ^ b) = 1 + 3 ^ (b + 1) * c := by
  induction b with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ b ih =>
    obtain ⟨c, mod, eq⟩ := ih
    let d := (3 : ℕ) ^ b
    refine ⟨c + 3 * (d * c ^ 2 + d ^ 2 * c ^ 3), by omega, ?_⟩
    calc
      (2 : ℕ) ^ (2 * 3 ^ (b + 1)) = ((2 : ℕ) ^ (2 * 3 ^ b)) ^ 3 := by
        rw [← pow_mul, pow_succ (3 : ℕ) b, mul_assoc]
      _ = _ := by
        rw [eq]
        simp only [pow_succ (3 : ℕ) (b + 1), pow_succ (3 : ℕ) b, ← show d = 3 ^ b from rfl]
        ring

private theorem period_congruence (b : ℕ) :
    (2 : ℕ) ^ (2 * 3 ^ b) ≡ 1 + 3 ^ (b + 1) [MOD 3 * 3 ^ (b + 1)] := by
  obtain ⟨c, hmod, hc⟩ := period_coefficient b
  obtain ⟨q, hq⟩ : ∃ q : ℕ, c = 1 + 3 * q := ⟨c / 3, by omega⟩
  rw [hc, hq]
  have eq : 1 + 3 ^ (b + 1) * (1 + 3 * q) =
      (1 + 3 ^ (b + 1)) + (3 * 3 ^ (b + 1)) * q := by ring
  rw [eq]
  exact add_mod_multiple _ _ _

private theorem linear_power (m j : ℕ) (div : 3 ∣ m) :
    (1 + m) ^ j ≡ 1 + m * j [MOD 3 * m] := by
  obtain ⟨q, hq⟩ := div
  induction j with
  | zero => exact Nat.ModEq.refl 1
  | succ j ih =>
    have expand : (1 + m * j) * (1 + m) = 1 + m * (j + 1) + (3 * m) * (q * j) := by
      rw [hq]
      ring
    rw [pow_succ]
    apply (ih.mul_right (1 + m)).trans
    rw [expand]
    exact add_mod_multiple _ _ _

private theorem two_choices :
    ∀ a c : ZMod 3, a ≠ 0 → c ≠ 0 → a = c ∨ a * 2 = c := by
  decide +kernel

private theorem next_digit (a d : ℤ) (na : (a : ZMod 3) ≠ 0) :
    ∃ j : ℕ, d ≡ a * (j : ℤ) [ZMOD 3] := by
  let z : ZMod 3 := (d : ZMod 3) / (a : ZMod 3)
  refine ⟨z.val, (ZMod.intCast_eq_intCast_iff d (a * (z.val : ℤ)) 3).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_comm]
  exact (div_mul_cancel₀ _ na).symm

private theorem power_congruent (b c lower : ℕ) (nc : ¬ 3 ∣ c) :
    ∃ e : ℕ, lower ≤ e ∧ 2 ^ e ≡ c [MOD 3 ^ (b + 1)] := by
  induction b with
  | zero =>
    have na : (2 : ZMod 3) ^ lower ≠ 0 := pow_ne_zero _ (by decide)
    have nz : (c : ZMod 3) ≠ 0 := fun eq => nc ((ZMod.natCast_eq_zero_iff c 3).mp eq)
    obtain eq | eq := two_choices ((2 : ZMod 3) ^ lower) (c : ZMod 3) na nz
    · refine ⟨lower, le_rfl, ?_⟩
      change 2 ^ lower ≡ c [MOD 3]
      apply (ZMod.natCast_eq_natCast_iff (2 ^ lower) c 3).mp
      push_cast
      exact eq
    · refine ⟨lower + 1, by omega, ?_⟩
      change 2 ^ (lower + 1) ≡ c [MOD 3]
      apply (ZMod.natCast_eq_natCast_iff (2 ^ (lower + 1)) c 3).mp
      push_cast
      rw [pow_succ]
      exact eq
  | succ b ih =>
    obtain ⟨e, bound, congruence⟩ := ih
    let m := (3 : ℕ) ^ (b + 1)
    let a := (2 : ℕ) ^ e
    have divm : 3 ∣ m := ⟨3 ^ b, by simp [m, pow_succ, mul_comm]⟩
    have divides : (m : ℤ) ∣ (c : ℤ) - (a : ℤ) := congruence.dvd
    obtain ⟨d, hd⟩ := divides
    have nz : ((a : ℤ) : ZMod 3) ≠ 0 := by
      dsimp [a]
      push_cast
      exact pow_ne_zero _ (by decide)
    obtain ⟨j, adjust⟩ := next_digit (a : ℤ) d nz
    obtain ⟨excess, he⟩ := adjust.symm.dvd
    have align : a * (1 + m * j) ≡ c [MOD 3 * m] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      refine ⟨excess, ?_⟩
      push_cast
      linear_combination hd + (m : ℤ) * he
    have advance :
        2 ^ (e + (2 * 3 ^ b) * j) ≡ a * (1 + m * j) [MOD 3 * m] := by
      rw [pow_add, pow_mul]
      exact (Nat.ModEq.refl a).mul (((period_congruence b).pow j).trans
        (linear_power m j divm))
    refine ⟨e + (2 * 3 ^ b) * j, by omega, ?_⟩
    have modulus : (3 : ℕ) ^ (b + 1 + 1) = 3 * m := by simp [m, pow_succ, mul_comm]
    rw [modulus]
    exact advance.trans align

private theorem residue_is_unit (g : ℕ) (gs : List ℕ) :
    ¬ 3 ∣ residueNumerator (g :: gs) := by
  induction gs generalizing g with
  | nil =>
    simpa [residueNumerator] using two_power_avoids_three g
  | cons q qs ih =>
    intro bad
    change 3 ∣ 2 ^ g * (3 ^ (qs.length + 1) + residueNumerator (q :: qs)) at bad
    have sum := (Nat.prime_three.dvd_mul.mp bad).resolve_left (two_power_avoids_three g)
    have base : 3 ∣ (3 : ℕ) ^ (qs.length + 1) := ⟨3 ^ qs.length, by rw [pow_succ, mul_comm]⟩
    apply ih q
    exact (Nat.dvd_add_iff_right base).mpr sum

private theorem residue_even {gs : List ℕ} (head : ∀ g ∈ gs, gs.head? = some g → 0 < g) :
    Even (residueNumerator gs) := by
  cases gs with
  | nil => simp [residueNumerator]
  | cons g gs =>
    have hg : 0 < g := head g (by simp) rfl
    unfold residueNumerator
    exact ((Nat.even_pow.mpr ⟨even_two, hg.ne'⟩)).mul_right _

private theorem realizes_word (gs : List ℕ) {h k : ℕ}
    (afterFirst : ∀ g ∈ gs.tail, 0 < g)
    (many : gs.sum < h) (big : 2 ^ gs.sum < k)
    (balance : 2 ^ h = 3 ^ gs.length * k + residueNumerator gs) :
    Trajectory k h gs.length := by
  induction gs generalizing h k with
  | nil =>
    simp only [List.length_nil, pow_zero, Nat.one_mul, residueNumerator, Nat.add_zero] at balance
    subst k
    simpa using add_halvings h Trajectory.stop
  | cons g gs ih =>
    have asSum : g + (h - g) = h := by simp only [List.sum_cons] at many; omega
    have splitPower : (2 : ℕ) ^ h = 2 ^ g * 2 ^ (h - g) := by
      rw [← pow_add, asSum]
    have divides : 2 ^ g ∣ 3 ^ (gs.length + 1) * k := by
      have hd : (2 : ℕ) ^ g ∣ 2 ^ h := ⟨2 ^ (h - g), splitPower⟩
      rw [balance] at hd
      change 2 ^ g ∣ 3 ^ (gs.length + 1) * k + 2 ^ g * (3 ^ gs.length + residueNumerator gs) at hd
      exact (Nat.dvd_add_iff_left (show 2 ^ g ∣ 2 ^ g * (3 ^ gs.length + residueNumerator gs)
        from ⟨_, rfl⟩)).mpr hd
    have coprime : Nat.Coprime (2 ^ g) (3 ^ (gs.length + 1)) :=
      ((by decide : Nat.Coprime 2 3).pow_left g).pow_right (gs.length + 1)
    obtain ⟨x, hx⟩ := coprime.dvd_of_dvd_mul_left divides
    have next : (2 : ℕ) ^ (h - g) = 3 ^ gs.length * (3 * x + 1) + residueNumerator gs := by
      apply mul_left_cancel₀ (by positivity : (2 : ℕ) ^ g ≠ 0)
      rw [← splitPower, balance, hx, List.length_cons, residueNumerator, pow_succ (3 : ℕ)]
      ring
    have nextMore : gs.sum < h - g := by simp only [List.sum_cons] at many; omega
    have xBig : 2 ^ gs.sum < x := by
      simp only [List.sum_cons, pow_add, hx] at big
      exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (2 : ℕ) ^ g)).mp big
    have positiveWord : ∀ j ∈ gs.tail, 0 < j := fun j mem =>
      afterFirst j (List.mem_of_mem_tail mem)
    have evenRes : Even (residueNumerator gs) :=
      residue_even (fun o mem _ => afterFirst o mem)
    have evenTotal : Even ((2 : ℕ) ^ (h - g)) :=
      Nat.even_pow.mpr ⟨even_two, by omega⟩
    have evenProd : Even (3 ^ gs.length * (3 * x + 1)) :=
      (Nat.even_add.mp (next ▸ evenTotal)).mpr evenRes
    have oddPow : Odd (3 ^ gs.length : ℕ) := (by decide : Odd (3 : ℕ)).pow
    have noEven : ¬ Even (3 ^ gs.length : ℕ) := by
      intro even
      have oddRemainder := Nat.odd_iff.mp oddPow
      have evenRemainder := Nat.even_iff.mp even
      omega
    have evenNext : Even (3 * x + 1) := (Nat.even_mul.mp evenProd).resolve_left noEven
    have xOdd : x % 2 = 1 := by have := Nat.even_iff.mp evenNext; omega
    have xPos : 1 < x := by
      have : 0 < (2 : ℕ) ^ gs.sum := by positivity
      omega
    have nextPath := ih positiveWord nextMore (by omega : 2 ^ gs.sum < 3 * x + 1) next
    have finalPath := add_halvings g (Trajectory.triple xPos xOdd nextPath)
    rw [hx, ← asSum]
    exact finalPath

theorem OMA.solution : type_of% @OMA.S_oeis_a265099.main := by
  intro n
  obtain ⟨j, score⟩ := every_floor n
  let gs := gaps j
  have nonempty := gaps_nonempty j
  have unit : ¬ 3 ∣ residueNumerator gs := by
    cases h : gs with
    | nil => exact (nonempty h).elim
    | cons first rest => exact residue_is_unit first rest
  let scale := (3 : ℕ) ^ gs.length
  let bound := scale * 2 ^ gs.sum + residueNumerator gs + gs.sum + 1
  obtain ⟨h, hbound, hc⟩ : ∃ h : ℕ, bound ≤ h ∧ (2 : ℕ) ^ h ≡ residueNumerator gs [MOD scale] := by
    cases len : gs.length with
    | zero => exact (nonempty (List.length_eq_zero_iff.mp len)).elim
    | succ b =>
      simpa only [scale, len, Nat.succ_eq_add_one] using power_congruent b (residueNumerator gs) bound unit
  have hbig : scale * 2 ^ gs.sum + residueNumerator gs < 2 ^ h := by
    have twoGrowth : h < (2 : ℕ) ^ h := Nat.lt_two_pow_self
    dsimp [bound] at hbound
    omega
  have hdvd : scale ∣ 2 ^ h - residueNumerator gs :=
    hc.symm.dvd' 
  obtain ⟨k, hk⟩ := hdvd
  have rel : (2 : ℕ) ^ h = scale * k + residueNumerator gs := by omega
  have klarge : 2 ^ gs.sum < k := by
    by_contra! small
    have compare := Nat.mul_le_mul_left scale small
    omega
  have path : Trajectory k h gs.length :=
    realizes_word gs (after_first_positive j)
      (by dsimp [bound] at hbound; omega) klarge rel
  obtain ⟨halves, thirds⟩ := trajectory_counts path
  have oneLe : 1 ≤ k := by
    have : 0 < (2 : ℕ) ^ gs.sum := by positivity
    omega
  refine ⟨k, oneLe, ?_⟩
  rw [halves, thirds]
  change ((2 ^ h / scale : ℕ) : ℤ) - (k : ℤ) = (n : ℤ)
  have pos : 0 < scale := by dsimp [scale]; positivity
  have quotient : (2 : ℕ) ^ h / scale = n + k := by
    rw [rel, add_comm, Nat.add_mul_div_left _ _ pos]
    exact congrArg (· + k) score
  rw [quotient]
  push_cast
  ring
