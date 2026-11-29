import OMAReductions.R_OeisA111114_conjecture_R1

/-!
# A finite descent in A111114

For the finite step of @eltociear's reduction, the single index 41112
works for every lower bound up to 40000. The two prime counts below
are computed by kernel reduction. Above 704, a number in the range
is prime exactly when it is coprime to 704 factorial.
-/

-- Credit: @KoaOkano
namespace A111114Certificate

private def primeBit (n : ℕ) : ℕ :=
  if n ≤ 704 then (if n.Prime then 1 else 0)
  else if n % 2 = 0 || n % 3 = 0 || n % 5 = 0 then 0
  else if n.gcd (Nat.factorial 704) = 1 then 1 else 0

private def tally : ℕ → ℕ → ℕ → ℕ
  | 0, s, n => if n = 0 then 0 else primeBit s
  | k+1, s, n =>
    let h := n / 2
    tally k s h + tally k (s+h) (n-h)

private theorem bit_correct {n : ℕ} (hn : n < 495616) :
    primeBit n = if n.Prime then 1 else 0 := by
  unfold primeBit
  split
  · rfl
  rename_i h
  by_cases hp : n.Prime
  · have h2 : ¬ 2 ∣ n := fun hd => by
      rcases hp.eq_one_or_self_of_dvd 2 hd with e | e <;> omega
    have h3 : ¬ 3 ∣ n := fun hd => by
      rcases hp.eq_one_or_self_of_dvd 3 hd with e | e <;> omega
    have h5 : ¬ 5 ∣ n := fun hd => by
      rcases hp.eq_one_or_self_of_dvd 5 hd with e | e <;> omega
    have hc : n.gcd (Nat.factorial 704) = 1 := hp.coprime_factorial_of_lt (by omega)
    simp [hp, hc, Nat.dvd_iff_mod_eq_zero] at *
    exact ⟨⟨h2, h3⟩, h5⟩
  · have hc : n.gcd (Nat.factorial 704) ≠ 1 := by
      intro hc
      have hm := (Nat.coprime_factorial_iff (m := n) (n := 704) (by omega)).1 hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      nlinarith [Nat.mul_self_le_mul_self (by omega : 705 ≤ n.minFac)]
    simp [hp, hc]

private theorem tally_correct (k s n : ℕ) (hlen : n ≤ 2^k) (htop : s+n ≤ 495616) :
    Nat.count Nat.Prime (s+n) = Nat.count Nat.Prime s + tally k s n := by
  induction k generalizing s n with
  | zero =>
    have hn : n ≤ 1 := by simpa using hlen
    interval_cases n
    · simp [tally]
    · rw [Nat.count_succ]
      simp [tally, bit_correct (n := s) (by omega)]
  | succ k ih =>
    have hh : n / 2 ≤ 2^k := by rw [pow_succ] at hlen; omega
    have hr : n - n/2 ≤ 2^k := by rw [pow_succ] at hlen; omega
    have h₁ := ih s (n/2) hh (by omega)
    have h₂ := ih (s+n/2) (n-n/2) hr (by omega)
    have heq : s+n/2+(n-n/2) = s+n := by omega
    rw [heq] at h₂
    simp only [tally]
    omega

private theorem count_step (n : ℕ) (p : n.Prime) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
  rw [Nat.count_succ, if_pos p]

private theorem count_four (n : ℕ) (p : n.Prime)
    (h1 : ¬ (n + 1).Prime) (h2 : ¬ (n + 2).Prime) (h3 : ¬ (n + 3).Prime) :
    Nat.count Nat.Prime (n+4) = Nat.count Nat.Prime n + 1 := by
  rw [Nat.count_succ (p := Nat.Prime) (n+3), if_neg h3, Nat.add_zero,
    Nat.count_succ (p := Nat.Prime) (n+2), if_neg h2, Nat.add_zero,
    Nat.count_succ (p := Nat.Prime) (n+1), if_neg h1, Nat.add_zero,
    count_step n p]

private theorem rank_eq (p i : ℕ) (hp : Nat.Prime p)
    (hc : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p :=
  hc ▸ Nat.nth_count hp

private theorem entry (n p s : ℕ) (hr : Nat.nth Nat.Prime (n-1) = p)
    (hs : Nat.count Nat.Prime (n+1) = s) : OeisA111114.a n = p / s :=
  congrArg₂ Nat.div hr hs

private theorem prime₁ : Nat.Prime 494563 := by norm_num
private theorem prime₂ : Nat.Prime 494567 := by norm_num
private theorem prime₃ : Nat.Prime 41113 := by norm_num
private theorem gap₁ : ¬ Nat.Prime (494563+1) := by norm_num
private theorem gap₂ : ¬ Nat.Prime (494563+2) := by norm_num
private theorem gap₃ : ¬ Nat.Prime (494563+3) := by norm_num

private theorem drop' (countLarge : Nat.count Nat.Prime 494563 = 41111)
    (countSmall : Nat.count Nat.Prime 41113 = 4300) :
    OeisA111114.a 41112 > OeisA111114.a 41113 := by
  have hc : Nat.count Nat.Prime 494567 = 41112 :=
    (count_four 494563 prime₁ gap₁ gap₂ gap₃).trans (congrArg (· + 1) countLarge)
  have hs : Nat.count Nat.Prime 41114 = 4301 :=
    (count_step 41113 prime₃).trans (congrArg (· + 1) countSmall)
  have a1 := entry 41112 494563 4300 (rank_eq 494563 41111 prime₁ countLarge) countSmall
  have a2 := entry 41113 494567 4301 (rank_eq 494567 41112 prime₂ hc) hs
  exact lt_of_eq_of_lt a2 (lt_of_lt_of_eq (by decide : 494567 / 4301 < 494563 / 4300) a1.symm)


/-- Extend a certified count by a block whose binary sum has been checked. -/
private theorem advance (s n before added : ℕ) (hlen : n ≤ 16384)
    (htop : s+n ≤ 495616) (hprev : Nat.count Nat.Prime s = before)
    (hblock : tally 14 s n = added) : Nat.count Nat.Prime (s+n) = before+added := by
  have h := tally_correct 14 s n hlen htop
  exact h.trans (congrArg₂ Nat.add hprev hblock)

private theorem count0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _

private theorem count16384 : Nat.count Nat.Prime 16384 = 1900 :=
  advance 0 16384 0 1900 (by decide) (by decide) count0 (by decide +kernel)

private theorem count32768 : Nat.count Nat.Prime 32768 = 3512 :=
  advance 16384 16384 1900 1612 (by decide) (by decide) count16384 (by decide +kernel)

private theorem count41113 : Nat.count Nat.Prime 41113 = 4300 :=
  advance 32768 8345 3512 788 (by decide) (by decide) count32768 (by decide +kernel)

private theorem count57497 : Nat.count Nat.Prime 57497 = 5827 :=
  advance 41113 16384 4300 1527 (by decide) (by decide) count41113 (by decide +kernel)

private theorem count73881 : Nat.count Nat.Prime 73881 = 7292 :=
  advance 57497 16384 5827 1465 (by decide) (by decide) count57497 (by decide +kernel)

private theorem count90265 : Nat.count Nat.Prime 90265 = 8742 :=
  advance 73881 16384 7292 1450 (by decide) (by decide) count73881 (by decide +kernel)

private theorem count106649 : Nat.count Nat.Prime 106649 = 10161 :=
  advance 90265 16384 8742 1419 (by decide) (by decide) count90265 (by decide +kernel)

private theorem count123033 : Nat.count Nat.Prime 123033 = 11567 :=
  advance 106649 16384 10161 1406 (by decide) (by decide) count106649 (by decide +kernel)

private theorem count139417 : Nat.count Nat.Prime 139417 = 12959 :=
  advance 123033 16384 11567 1392 (by decide) (by decide) count123033 (by decide +kernel)

private theorem count155801 : Nat.count Nat.Prime 155801 = 14345 :=
  advance 139417 16384 12959 1386 (by decide) (by decide) count139417 (by decide +kernel)

private theorem count172185 : Nat.count Nat.Prime 172185 = 15682 :=
  advance 155801 16384 14345 1337 (by decide) (by decide) count155801 (by decide +kernel)

private theorem count188569 : Nat.count Nat.Prime 188569 = 17044 :=
  advance 172185 16384 15682 1362 (by decide) (by decide) count172185 (by decide +kernel)

private theorem count204953 : Nat.count Nat.Prime 204953 = 18378 :=
  advance 188569 16384 17044 1334 (by decide) (by decide) count188569 (by decide +kernel)

private theorem count221337 : Nat.count Nat.Prime 221337 = 19724 :=
  advance 204953 16384 18378 1346 (by decide) (by decide) count204953 (by decide +kernel)

private theorem count237721 : Nat.count Nat.Prime 237721 = 21033 :=
  advance 221337 16384 19724 1309 (by decide) (by decide) count221337 (by decide +kernel)

private theorem count254105 : Nat.count Nat.Prime 254105 = 22371 :=
  advance 237721 16384 21033 1338 (by decide) (by decide) count237721 (by decide +kernel)

private theorem count270489 : Nat.count Nat.Prime 270489 = 23683 :=
  advance 254105 16384 22371 1312 (by decide) (by decide) count254105 (by decide +kernel)

private theorem count286873 : Nat.count Nat.Prime 286873 = 24985 :=
  advance 270489 16384 23683 1302 (by decide) (by decide) count270489 (by decide +kernel)

private theorem count303257 : Nat.count Nat.Prime 303257 = 26255 :=
  advance 286873 16384 24985 1270 (by decide) (by decide) count286873 (by decide +kernel)

private theorem count319641 : Nat.count Nat.Prime 319641 = 27579 :=
  advance 303257 16384 26255 1324 (by decide) (by decide) count303257 (by decide +kernel)

private theorem count336025 : Nat.count Nat.Prime 336025 = 28873 :=
  advance 319641 16384 27579 1294 (by decide) (by decide) count319641 (by decide +kernel)

private theorem count352409 : Nat.count Nat.Prime 352409 = 30167 :=
  advance 336025 16384 28873 1294 (by decide) (by decide) count336025 (by decide +kernel)

private theorem count368793 : Nat.count Nat.Prime 368793 = 31443 :=
  advance 352409 16384 30167 1276 (by decide) (by decide) count352409 (by decide +kernel)

private theorem count385177 : Nat.count Nat.Prime 385177 = 32698 :=
  advance 368793 16384 31443 1255 (by decide) (by decide) count368793 (by decide +kernel)

private theorem count401561 : Nat.count Nat.Prime 401561 = 33970 :=
  advance 385177 16384 32698 1272 (by decide) (by decide) count385177 (by decide +kernel)

private theorem count417945 : Nat.count Nat.Prime 417945 = 35224 :=
  advance 401561 16384 33970 1254 (by decide) (by decide) count401561 (by decide +kernel)

private theorem count434329 : Nat.count Nat.Prime 434329 = 36508 :=
  advance 417945 16384 35224 1284 (by decide) (by decide) count417945 (by decide +kernel)

private theorem count450713 : Nat.count Nat.Prime 450713 = 37769 :=
  advance 434329 16384 36508 1261 (by decide) (by decide) count434329 (by decide +kernel)

private theorem count467097 : Nat.count Nat.Prime 467097 = 38990 :=
  advance 450713 16384 37769 1221 (by decide) (by decide) count450713 (by decide +kernel)

private theorem count483481 : Nat.count Nat.Prime 483481 = 40275 :=
  advance 467097 16384 38990 1285 (by decide) (by decide) count467097 (by decide +kernel)

private theorem count494563 : Nat.count Nat.Prime 494563 = 41111 :=
  advance 483481 11082 40275 836 (by decide) (by decide) count483481 (by decide +kernel)

end A111114Certificate

theorem OMA.solution : OMA.R_OeisA111114_conjecture_R1.H1 := by
  intro N hN
  exact ⟨41112, by omega, by decide,
    A111114Certificate.drop' A111114Certificate.count494563 A111114Certificate.count41113⟩
