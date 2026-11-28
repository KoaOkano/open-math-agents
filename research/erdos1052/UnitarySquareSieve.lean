import Mathlib

/-!
# Infinite prime-square obstructions at every positive binary valuation

For any positive t one can choose an odd prime q other than three dividing
3^(2^t)+1. Then q² divides 3^e+1 for every odd multiple e of 2^t q. There
is a corresponding family for 2^a+1.
-/

namespace KoaOkano.UnitarySquareSieve

/-- Lifting a prime from the base term to its square needs only an odd
multiple of that prime as exponent. -/
theorem square_from_odd_multiple {q x m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : q ∣ x+1) (hm : q ∣ m) (odd : Odd m) : q^2 ∣ x^m+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have no : ¬ q ∣ x := by
    intro dx
    exact hq.not_dvd_one ((Nat.dvd_add_right dx).mp hx)
  have val := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hx no odd
  rw [one_pow] at val
  have v₁ : 1 ≤ padicValNat q (x+1) :=
    (padicValNat_dvd_iff_le_of_ne_one hq.ne_one (Nat.succ_ne_zero x)).mp (by simpa using hx)
  have v₂ : 1 ≤ padicValNat q m :=
    (padicValNat_dvd_iff_le_of_ne_one hq.ne_one odd.pos.ne').mp (by simpa using hm)
  apply (padicValNat_dvd_iff_le_of_ne_one (a := x^m+1) hq.ne_one (by positivity)).mpr
  rw [val]
  exact Nat.add_le_add v₁ v₂

private theorem choice_three (t : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 3^(2^(t+1))+1 := by
  let u := 3^(2^(t+1))
  have expEq : (3:ℕ)^(2^(t+1))=9^(2^t) := by
    rw [pow_succ, Nat.mul_comm (2^t) 2, pow_mul]
    rfl
  have congr : u ≡ 1 [MOD 4] := by
    dsimp [u]
    rw [expEq]
    simpa using (show 9 ≡ 1 [MOD 4] by decide).pow (2^t)
  change u%4=1%4 at congr
  have hp : 0 < (2:ℕ)^t := pow_pos (by decide) _
  have large : 9 ≤ u := by
    dsimp [u]
    rw [expEq]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 9) (show 1 ≤ 2^t by omega)
  let V := (u+1)/2
  have twice : u+1=2*V := by dsimp [V]; omega
  have odd : V%2=1 := by dsimp [V]; omega
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by dsimp [V]; omega : V ≠ 1)
  have root : q ∣ u+1 := twice ▸ dvd_mul_of_dvd_right dv 2
  have three : 3 ∣ u := dvd_pow_self 3 (pow_pos (by decide : 0<(2:ℕ)) _).ne'
  refine ⟨q,pr,?_,?_,root⟩
  · rintro rfl
    omega
  · rintro rfl
    omega

private theorem choice_two (t : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^(2^(t+1))+1 := by
  let u := 2^(2^(t+1))
  have expEq : (2:ℕ)^(2^(t+1))=4^(2^t) := by
    rw [pow_succ, Nat.mul_comm (2^t) 2, pow_mul]
    rfl
  have congr : u ≡ 1 [MOD 3] := by
    dsimp [u]
    rw [expEq]
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (2^t)
  change u%3=1%3 at congr
  have pos : 0 < u := pow_pos (by decide) _
  have even : 2 ∣ u := dvd_pow_self 2 (pow_pos (by decide : 0<(2:ℕ)) _).ne'
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : u+1 ≠ 1)
  exact ⟨q,pr,fun h => by subst q; omega,fun h => by subst q; omega,dv⟩

/-- The excluded exponents have binary valuation exactly t; t can exceed
the valuations in any prescribed finite list. -/
theorem square_progressions (base t : ℕ) (which : base=2 ∨ base=3) (positive : 0<t) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q ∣ base^(2^t)+1 ∧
      ∀ m : ℕ, Odd m → q^2 ∣ base^(2^t*q*m)+1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have choose : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q ∣ base^(2^(u+1))+1 := by
    rcases which with rfl | rfl
    · exact choice_two u
    · exact choice_three u
  obtain ⟨q,pr,n2,n3,root⟩ := choose
  refine ⟨q,pr,n2,n3,root,fun m hm => ?_⟩
  rw [Nat.mul_assoc,pow_mul]
  exact square_from_odd_multiple pr n2 root (dvd_mul_right _ _) ((pr.odd_of_ne_two n2).mul hm)

end KoaOkano.UnitarySquareSieve
