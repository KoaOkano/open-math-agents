import OMAReductions.R_OeisA228828_conjecture_R1

/-!
# A witness above every bound through 299000 in A228828

The number 299911 works for the entire range. Its prime count is
25990, and 299911 squared plus 25990 is the prime 89946633911.
The Lucas primality checker is adapted from @ehsanmok’s A231577 proof.
The count is checked in blocks with a factorial coprimality test.
-/

-- Credit: @KoaOkano
namespace A228828Witness

private def primeBit (n : ℕ) : ℕ :=
  if n ≤ 548 then (if n.Prime then 1 else 0)
  else if n % 2 = 0 || n % 3 = 0 || n % 5 = 0 then 0
  else if n.gcd (Nat.factorial 548) = 1 then 1 else 0

private def tally : ℕ → ℕ → ℕ → ℕ
  | 0, s, n => if n = 0 then 0 else primeBit s
  | k+1, s, n =>
    let h := n / 2
    tally k s h + tally k (s+h) (n-h)

private theorem bit_correct {n : ℕ} (hn : n < 300304) :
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
    have hc : n.gcd (Nat.factorial 548) = 1 := hp.coprime_factorial_of_lt (by omega)
    simp [hp, hc, Nat.dvd_iff_mod_eq_zero] at *
    exact ⟨⟨h2, h3⟩, h5⟩
  · have hc : n.gcd (Nat.factorial 548) ≠ 1 := by
      intro hc
      have hm := (Nat.coprime_factorial_iff (m := n) (n := 548) (by omega)).1 hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      nlinarith [Nat.mul_self_le_mul_self (by omega : 549 ≤ n.minFac)]
    simp [hp, hc]

private theorem tally_correct (k s n : ℕ) (hlen : n ≤ 2^k) (htop : s+n ≤ 300304) :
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

/-- Extend a certified count by a block whose binary sum has been checked. -/
private theorem advance (s n before added : ℕ) (hlen : n ≤ 16384)
    (htop : s+n ≤ 300304) (hprev : Nat.count Nat.Prime s = before)
    (hblock : tally 14 s n = added) : Nat.count Nat.Prime (s+n) = before+added := by
  have h := tally_correct 14 s n hlen htop
  exact h.trans (congrArg₂ Nat.add hprev hblock)

private theorem count0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _

private theorem count16384 : Nat.count Nat.Prime 16384 = 1900 :=
  advance 0 16384 0 1900 (by decide) (by decide) count0 (by decide +kernel)

private theorem count32768 : Nat.count Nat.Prime 32768 = 3512 :=
  advance 16384 16384 1900 1612 (by decide) (by decide) count16384 (by decide +kernel)

private theorem count49152 : Nat.count Nat.Prime 49152 = 5051 :=
  advance 32768 16384 3512 1539 (by decide) (by decide) count32768 (by decide +kernel)

private theorem count65536 : Nat.count Nat.Prime 65536 = 6542 :=
  advance 49152 16384 5051 1491 (by decide) (by decide) count49152 (by decide +kernel)

private theorem count81920 : Nat.count Nat.Prime 81920 = 8009 :=
  advance 65536 16384 6542 1467 (by decide) (by decide) count65536 (by decide +kernel)

private theorem count98304 : Nat.count Nat.Prime 98304 = 9439 :=
  advance 81920 16384 8009 1430 (by decide) (by decide) count81920 (by decide +kernel)

private theorem count114688 : Nat.count Nat.Prime 114688 = 10846 :=
  advance 98304 16384 9439 1407 (by decide) (by decide) count98304 (by decide +kernel)

private theorem count131072 : Nat.count Nat.Prime 131072 = 12251 :=
  advance 114688 16384 10846 1405 (by decide) (by decide) count114688 (by decide +kernel)

private theorem count147456 : Nat.count Nat.Prime 147456 = 13631 :=
  advance 131072 16384 12251 1380 (by decide) (by decide) count131072 (by decide +kernel)

private theorem count163840 : Nat.count Nat.Prime 163840 = 14999 :=
  advance 147456 16384 13631 1368 (by decide) (by decide) count147456 (by decide +kernel)

private theorem count180224 : Nat.count Nat.Prime 180224 = 16357 :=
  advance 163840 16384 14999 1358 (by decide) (by decide) count163840 (by decide +kernel)

private theorem count196608 : Nat.count Nat.Prime 196608 = 17704 :=
  advance 180224 16384 16357 1347 (by decide) (by decide) count180224 (by decide +kernel)

private theorem count212992 : Nat.count Nat.Prime 212992 = 19045 :=
  advance 196608 16384 17704 1341 (by decide) (by decide) count196608 (by decide +kernel)

private theorem count229376 : Nat.count Nat.Prime 229376 = 20379 :=
  advance 212992 16384 19045 1334 (by decide) (by decide) count212992 (by decide +kernel)

private theorem count245760 : Nat.count Nat.Prime 245760 = 21695 :=
  advance 229376 16384 20379 1316 (by decide) (by decide) count229376 (by decide +kernel)

private theorem count262144 : Nat.count Nat.Prime 262144 = 23000 :=
  advance 245760 16384 21695 1305 (by decide) (by decide) count245760 (by decide +kernel)

private theorem count278528 : Nat.count Nat.Prime 278528 = 24318 :=
  advance 262144 16384 23000 1318 (by decide) (by decide) count262144 (by decide +kernel)

private theorem count294912 : Nat.count Nat.Prime 294912 = 25607 :=
  advance 278528 16384 24318 1289 (by decide) (by decide) count278528 (by decide +kernel)

private theorem count299912 : Nat.count Nat.Prime 299912 = 25990 :=
  advance 294912 5000 25607 383 (by decide) (by decide) count294912 (by decide +kernel)


/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 96 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 96 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2
private theorem witness_prime : Nat.Prime 89946633911 := by
  apply pratt 89946633911 14 [(2,1),(5,1),(7,2),(73,1),(1451,1),(1733,1)] (by decide +kernel) (by decide)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num


end A228828Witness

theorem OMA.solution : OMA.R_OeisA228828_conjecture_R1.H1 := by
  classical
  intro M hM
  let P := fun v : ℕ => (v ^ 2 + Nat.primeCounting v).Prime
  have hc : Nat.primeCounting 299911 = 25990 := A228828Witness.count299912
  have good : P 299911 := by
    change (299911 ^ 2 + Nat.primeCounting 299911).Prime
    rw [hc]
    exact A228828Witness.witness_prime
  let n := Nat.count P 299911
  have he : Nat.nth P n = 299911 := Nat.nth_count good
  exact ⟨n, by change M < Nat.nth P n; omega, by change Nat.nth P n ≤ 299994; omega⟩
