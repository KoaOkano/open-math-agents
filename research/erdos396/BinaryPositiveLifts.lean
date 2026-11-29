import Mathlib

/-! An exact finite test for universal local divisibility on one prime-power residue class. -/

namespace KoaOkano.BinaryPositiveLifts

open Finset

private theorem val_of_small {p a x r : ℕ} (hp : p.Prime) (pos : 0<r)
    (small : r<p^a) (nz : x ≠ 0) (cong : x ≡ r [MOD p^a]) :
    x.factorization p = r.factorization p := by
  let v := r.factorization p
  have lt : v<a := by
    by_contra! bad
    exact (not_le_of_gt small) (Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr bad))
  have eqv (j) (hj : j ≤ a) : j ≤ x.factorization p ↔ j ≤ v := by
    exact (hp.pow_dvd_iff_le_factorization nz).symm.trans
      ((cong.dvd_iff (pow_dvd_pow p hj)).trans (hp.pow_dvd_iff_le_factorization pos.ne'))
  have low := (eqv v lt.le).mpr le_rfl
  have high := eqv (v+1) lt
  change x.factorization p = v
  omega

private theorem desc_at_residue {p a n r L : ℕ} (hp : p.Prime) (hr : r<p^a)
    (fits : L ≤ r) (valid : L ≤ n) (cong : n ≡ r [MOD p^a]) :
    (n.descFactorial L).factorization p = (r.descFactorial L).factorization p := by
  have npos (i) (hi : i ∈ range L) : n-i ≠ 0 := by have := mem_range.mp hi; omega
  have rpos (i) (hi : i ∈ range L) : r-i ≠ 0 := by have := mem_range.mp hi; omega
  rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply npos,Nat.factorization_prod_apply rpos]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  exact val_of_small hp (by omega) (by omega) (npos i hi)
    (cong.sub_right (by omega) (by omega))

private theorem two_lt_next {p a r : ℕ} (hp : p.Prime) (hr : r < p^a) :
    r+r < p^(a+1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (p^a) hp.two_le
  omega

private theorem carry_set {p n T : ℕ} (hp : p.Prime) (h : Nat.log p (n+n)<T) :
    n.centralBinom.factorization p =
      ((Ico 1 T).filter (fun i => p^i ≤ n%p^i+n%p^i)).card := by
  simpa only [Nat.centralBinom,two_mul] using
    (Nat.factorization_choose' (n:=n) (k:=n) hp h)


/-- Every binary lift with a nonzero upper block adds a carry at the
highest set bit, beyond all carries of the least residue. -/
theorem binary_high_lift {a n r : ℕ} (hr : r<2^a) (high : 2^a≤n) (cong : n ≡ r [MOD 2^a]) :
    r.centralBinom.factorization 2 + 1 ≤ n.centralBinom.factorization 2 := by
  let j := Nat.log 2 n + 1
  let T := max (Nat.log 2 (n+n)) j + 1
  let R := (Ico 1 (a+1)).filter (fun i => 2^i≤r%2^i+r%2^i)
  let N := (Ico 1 T).filter (fun i => 2^i≤n%2^i+n%2^i)
  have nz : n ≠ 0 := by have := pow_pos (by decide : 0<2) a; omega
  have aj : a<j := Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide) nz).mpr high)
  have jt : j<T := Nat.lt_succ_of_le (le_max_right _ _)
  have inc : insert j R ⊆ N := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have upper : n<2^j := Nat.lt_pow_succ_log_self (by decide : 1<2) _
      have occur : 2^j≤n+n := by
        change 2^(Nat.log 2 n+1)≤n+n
        rw [pow_succ]
        have := Nat.pow_log_le_self 2 nz
        omega
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [j]; omega,jt⟩,?_⟩
      simpa only [Nat.mod_eq_of_lt upper] using occur
    · obtain ⟨pos,digit⟩ := mem_filter.mp hi
      obtain ⟨one,ia⟩ := mem_Ico.mp pos
      have low : i≤a := by omega
      have same : n%2^i=r%2^i := cong.of_dvd (pow_dvd_pow 2 low)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨one,by omega⟩,by simpa only [same] using digit⟩
  have outside : j∉R := by intro h; have := (mem_Ico.mp (mem_filter.mp h).1).2; omega
  have size := card_le_card inc
  rw [card_insert_of_notMem outside] at size
  rw [carry_set Nat.prime_two (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero a) (two_lt_next Nat.prime_two hr)),
      carry_set (T:=T) Nat.prime_two (Nat.lt_succ_of_le (le_max_left _ _))]
  exact size

/-- A lift with one high binary digit realizes the minimum possible
positive-lift supply, no matter how far away the digit is. -/
theorem binary_single_high {a b r : ℕ} (hr : r<2^a) (ab : a≤b) :
    (2^b+r).centralBinom.factorization 2 = r.centralBinom.factorization 2+1 := by
  let n := 2^b+r
  have place : 2^a≤2^b := Nat.pow_le_pow_right (by decide) ab
  have congr : n ≡ r [MOD 2^a] := by
    change (2^b+r)%2^a = r%2^a
    simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 ab)]
  apply le_antisymm _ (binary_high_lift hr (by dsimp [n]; omega) congr)
  have upper : n+n<2^(b+2) := by dsimp [n]; rw [pow_add]; omega
  rw [carry_set (n:=n) Nat.prime_two (Nat.log_lt_of_lt_pow' (by omega : b+2≠0) upper),
      carry_set Nat.prime_two (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero a) (two_lt_next Nat.prime_two hr))]
  let R := (Ico 1 (a+1)).filter (fun i => 2^i≤r%2^i+r%2^i)
  have inc : (Ico 1 (b+2)).filter (fun i => 2^i≤n%2^i+n%2^i) ⊆ insert (b+1) R := by
    intro i hi
    obtain ⟨pos,carries⟩ := mem_filter.mp hi
    obtain ⟨one,bnd⟩ := mem_Ico.mp pos
    by_cases endbit : i=b+1
    · exact mem_insert.mpr (Or.inl endbit)
    have ib : i≤b := by omega
    have same : n%2^i=r%2^i := by
      dsimp [n]
      simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 ib)]
    rw [same] at carries
    have small : i≤a := by
      by_contra! bad
      have gap := two_lt_next Nat.prime_two hr
      have powers := Nat.pow_le_pow_right (by decide : 0<2) bad
      have low := Nat.mod_le r (2^i)
      omega
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨one,by omega⟩,carries⟩)
  exact (card_le_card inc).trans (card_insert_le _ _)

theorem binary_tail_iff {a r L : ℕ} (hr : r<2^a) (fits : L≤r) :
    (∀ n : ℕ, 2^a≤n → n ≡ r [MOD 2^a] →
        (n.descFactorial L).factorization 2 ≤ n.centralBinom.factorization 2) ↔
    (r.descFactorial L).factorization 2 ≤ r.centralBinom.factorization 2+1 := by
  constructor
  · intro all
    let n := 2^a+r
    have congr : n ≡ r [MOD 2^a] := by dsimp [n,Nat.ModEq]; simp
    have h := all n (Nat.le_add_right _ _) congr
    rw [desc_at_residue Nat.prime_two hr fits (by dsimp [n]; omega) congr,
        binary_single_high hr le_rfl] at h
    exact h
  · intro good n high congr
    rw [desc_at_residue Nat.prime_two hr fits (by omega) congr]
    exact good.trans (binary_high_lift hr high congr)

end KoaOkano.BinaryPositiveLifts
