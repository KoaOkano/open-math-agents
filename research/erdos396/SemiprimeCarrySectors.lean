import Mathlib

/-!
For a term `c*p*r+i` near a multiple of two primes, the theorem
`semiprime_sector` characterizes divisibility of its middle binomial coefficient
by `p*r`. Below the cubic cutoff only two base-prime carries are possible.
The first digit is too small to carry, so the second digit decides exactly.
At cofactor one the two tests give the single interval `3*p ≤ 2*r ≤ 4*p`.

This applies Kummer's theorem as formalized in Mathlib. A sufficient sector
for balanced semiprimes appears in the Left to Solve reduction
`Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2`. The converse here also handles
arbitrary cofactors subject to the explicit cubic cutoff.
-/

namespace KoaOkano.SemiprimeCarrySectors

private theorem two_digits {p u i : ℕ} (hp : 0 < p) (hi : i < p) :
    (p*u+i) % p^2 = p*(u%p)+i := by
  have rem := Nat.mod_lt u hp
  have decomp := Nat.mod_add_div u p
  have bound : p*(u%p)+i < p^2 := by
    have h := Nat.mul_le_mul_left p (show u%p+1 ≤ p by omega)
    nlinarith [h]
  have split : p*u+i = p*(u%p)+i+p^2*(u/p) := by
    calc
      p*u+i = p*(u%p+p*(u/p))+i := by rw [decomp]
      _ = _ := by ring
  rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

/-- The one-prime version of the second-digit test. -/
theorem prime_sector {p u i : ℕ} (hp : p.Prime) (hi : 2*i < p)
    (small : 2*(p*u+i) < p^3) :
    p ∣ (p*u+i).centralBinom ↔ p ≤ 2*(u%p) := by
  let n := p*u+i
  have log_bound : Nat.log p (n+n) < 3 :=
    Nat.log_lt_of_lt_pow' (by decide) (by simpa [n,two_mul] using small)
  have kum := Nat.factorization_choose' (n:=n) (k:=n) hp log_bound
  have factor : n.centralBinom.factorization p =
      ((Finset.Ico 1 3).filter fun j => p^j ≤ n%p^j+n%p^j).card := by
    simpa [Nat.centralBinom,two_mul] using kum
  have dvd_iff : p ∣ n.centralBinom ↔ 0 < n.centralBinom.factorization p := by
    constructor
    · exact hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n)
    · intro h
      by_contra hd
      simp [Nat.factorization_eq_zero_of_not_dvd hd] at h
  have rem_one : n%p = i := by
    dsimp [n]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have rem_two : n%p^2 = p*(u%p)+i := two_digits hp.pos (by omega)
  change p ∣ n.centralBinom ↔ _
  rw [dvd_iff,factor,Finset.card_pos]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hj,carry⟩ := Finset.mem_filter.mp hj
    obtain ⟨jl,jh⟩ := Finset.mem_Ico.mp hj
    have cases : j=1 ∨ j=2 := by omega
    rcases cases with rfl | rfl
    · rw [pow_one,rem_one] at carry
      omega
    · rw [rem_two] at carry
      by_contra! h
      have scaled := Nat.mul_le_mul_left p (show 2*(u%p)+1 ≤ p by omega)
      nlinarith
  · intro h
    refine ⟨2,Finset.mem_filter.mpr ⟨by decide,?_⟩⟩
    rw [rem_two]
    nlinarith [Nat.mul_le_mul_left p h]

/-- A necessary and sufficient pair of residue tests at a fixed cofactor. -/
theorem semiprime_sector {p r c i : ℕ} (hp : p.Prime) (hr : r.Prime)
    (order : p < r) (hi : 2*i < p) (small : 2*(c*p*r+i) < p^3) :
    p*r ∣ (c*p*r+i).centralBinom ↔
      p ≤ 2*((c*r)%p) ∧ r ≤ 2*((c*p)%r) := by
  have up : p^3 ≤ r^3 := Nat.pow_le_pow_left order.le _
  have left : p ∣ (c*p*r+i).centralBinom ↔ p ≤ 2*((c*r)%p) := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using
      (prime_sector (p:=p) (u:=c*r) hp hi (by simpa [mul_comm,mul_left_comm,mul_assoc] using small))
  have right : r ∣ (c*p*r+i).centralBinom ↔ r ≤ 2*((c*p)%r) := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using
      (prime_sector (p:=r) (u:=c*p) hr (hi.trans order)
        (by simpa [mul_comm,mul_left_comm,mul_assoc] using small.trans_le up))
  rw [← left,← right]
  constructor
  · exact fun h => ⟨dvd_trans (dvd_mul_right p r) h,dvd_trans (dvd_mul_left r p) h⟩
  · exact fun h => ((Nat.coprime_primes hp hr).mpr order.ne).mul_dvd_of_dvd_of_dvd h.1 h.2

/-- With cofactor one only the balanced interval between 3p/2 and 2p works. -/
theorem cofactor_one {p r i : ℕ} (hp : p.Prime) (hr : r.Prime)
    (order : p < r) (hi : 2*i < p) (small : 2*(p*r+i) < p^3) :
    p*r ∣ (p*r+i).centralBinom ↔ 3*p ≤ 2*r ∧ r ≤ 2*p := by
  have s := semiprime_sector (c:=1) hp hr order hi (by simpa using small)
  simp only [one_mul,Nat.mod_eq_of_lt order] at s
  rw [s]
  by_cases edge : r = 2*p
  · exfalso
    have hd : p ∣ r := by rw [edge,mul_comm]; exact dvd_mul_right _ _
    exact order.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
  constructor <;> rintro ⟨lower,upper⟩
  · have sub_lt : r-p < p := by omega
    have rem : r%p = r-p := by rw [Nat.mod_eq_sub_mod order.le,Nat.mod_eq_of_lt sub_lt]
    rw [rem] at lower
    omega
  · have sub_lt : r-p < p := by omega
    rw [Nat.mod_eq_sub_mod order.le,Nat.mod_eq_of_lt sub_lt]
    omega

end KoaOkano.SemiprimeCarrySectors
