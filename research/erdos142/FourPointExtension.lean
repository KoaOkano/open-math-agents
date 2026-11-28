import Mathlib

/-!
# A four-point extension for progression-free sets

Translate the old right endpoint to 0. Appending 1, 2, 3, 4 with one hole
increases the allowed progression length by one. The construction works for
all old sets when the length is 0, 1, 2 or 5 modulo 6.
-/

namespace KoaOkano.FourPointExtension

/-- A progression is listed backwards from its greatest term. -/
def Free (k : ℕ) (S : Set ℤ) : Prop :=
  ¬ ∃ z d : ℤ, 0 < d ∧ ∀ j : ℕ, j < k → z - (j : ℤ)*d ∈ S

def extend (S : Set ℤ) (h : ℤ) : Set ℤ :=
  S ∪ {x | 1 ≤ x ∧ x ≤ 4 ∧ x ≠ h}

private def Row (S : Set ℤ) (n : ℕ) (offset stride : ℤ) : Prop :=
  ∀ i : ℕ, i < n → -(offset + (i : ℤ)*stride) ∈ S

private theorem data_of_failure {k : ℕ} {S : Set ℤ} {h : ℤ}
    (nonpos : ∀ x ∈ S, x ≤ 0) (free : Free k S) (hh : 0 < h)
    (fails : ¬ Free (k+1) (extend S h)) :
    ∃ z d : ℤ, 0 < d ∧ 1 ≤ z-d ∧ z ≤ 4 ∧
      (∀ j : ℕ, j ≤ k → z-(j : ℤ)*d ≠ h) ∧
      (∀ j : ℕ, j ≤ k → z-(j : ℤ)*d ≤ 0 → z-(j : ℤ)*d ∈ S) := by
  classical
  obtain ⟨z, d, hd, all⟩ := Classical.not_not.mp fails
  have wasOld (j : ℕ) (hj : j ≤ k) (le : z-(j : ℤ)*d ≤ 0) : z-(j : ℤ)*d ∈ S := by
    rcases all j (by omega) with hold | ⟨hp, _, _⟩
    · exact hold
    · omega
  have second : 1 ≤ z-d := by
    by_contra! small
    apply free
    refine ⟨z-d, d, hd, ?_⟩
    intro j hj
    have eq : z-((j+1 : ℕ) : ℤ)*d = z-d-(j : ℤ)*d := by push_cast; ring
    rw [← eq]
    apply wasOld (j+1) (by omega)
    rw [eq]
    have := mul_nonneg (Int.natCast_nonneg j) hd.le
    omega
  have top : z ∈ extend S h := by simpa using all 0 (by omega)
  refine ⟨z,d,hd,second,?_,?_,wasOld⟩
  · rcases top with old | ⟨_, le, _⟩
    · have := nonpos _ old
      omega
    · exact le
  · intro j hj
    rcases all j (by omega) with old | ⟨_, _, ne⟩
    · have := nonpos _ old
      omega
    · exact ne

private theorem first_four_exclusions {k : ℕ} {z d h : ℤ} (hk : 3 ≤ k)
    (miss : ∀ j : ℕ, j ≤ k → z-(j : ℤ)*d ≠ h) :
    z ≠ h ∧ z-d ≠ h ∧ z-2*d ≠ h ∧ z-3*d ≠ h := by
  exact ⟨by simpa using miss 0 (by omega), by simpa using miss 1 (by omega),
         by simpa using miss 2 (by omega), by simpa using miss 3 (by omega)⟩

private theorem extract_row {k m n : ℕ} {S : Set ℤ} {z d offset : ℤ}
    (hd : 0 < d) (count : n+m ≤ k+1) (off : 0 ≤ offset) (align : z+offset = (m : ℤ)*d)
    (old : ∀ j : ℕ, j ≤ k → z-(j : ℤ)*d ≤ 0 → z-(j : ℤ)*d ∈ S) :
    Row S n offset d := by
  intro i hi
  have eq : z-((i+m : ℕ) : ℤ)*d = -(offset+(i : ℤ)*d) := by
    push_cast
    rw [add_mul, ← align]
    ring
  rw [← eq]
  apply old (i+m) (by omega)
  rw [eq]
  have := mul_nonneg (Int.natCast_nonneg i) hd.le
  omega

private theorem even_odd_conflict {k : ℕ} {S : Set ℤ} (hk : 3 ≤ k)
    (free : Free k S) (even : Row S (k-1) 0 2) (odd : Row S (k-1) 1 2) : False := by
  apply free
  refine ⟨0, 1, by norm_num, ?_⟩
  intro j hj
  by_cases h : j % 2 = 0
  · have e := even (j/2) (by omega)
    convert e using 1
    omega
  · have o := odd (j/2) (by omega)
    convert o using 1
    omega

private theorem three_rows {k : ℕ} {S : Set ℤ} (hk : 3 ≤ k)
    (nonpos : ∀ x ∈ S, x ≤ 0) (free : Free k S)
    (bad : ∀ h : ℤ, 1 ≤ h → h ≤ 4 → ¬Free (k+1) (extend S h)) :
    Row S (k-1) 0 2 ∧ Row S (k-2) 0 1 ∧ Row S (k-1) 2 3 := by
  have even : Row S (k-1) 0 2 := by
    obtain ⟨z,d,hd,hs,hz,miss,old⟩ :=
      data_of_failure nonpos free (by norm_num : (0:ℤ)<1) (bad 1 (by norm_num) (by norm_num))
    obtain ⟨m0,m1,m2,m3⟩ := first_four_exclusions hk miss
    have he : z=4 ∧ d=2 := by omega
    obtain ⟨rfl,rfl⟩ := he
    exact extract_row (m := 2) hd (by omega) (by norm_num) (by norm_num) old
  have noOdd := even_odd_conflict hk free even
  have strideThree : Row S (k-1) 2 3 := by
    obtain ⟨z,d,hd,hs,hz,miss,old⟩ :=
      data_of_failure nonpos free (by norm_num : (0:ℤ)<2) (bad 2 (by norm_num) (by norm_num))
    obtain ⟨m0,m1,m2,m3⟩ := first_four_exclusions hk miss
    have he : (z=3 ∧ d=2) ∨ (z=4 ∧ d=3) := by omega
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (noOdd (extract_row (m := 2) hd (by omega) (by norm_num) (by norm_num) old)).elim
    · exact extract_row (m := 2) hd (by omega) (by norm_num) (by norm_num) old
  refine ⟨even, ?_, strideThree⟩
  obtain ⟨z,d,hd,hs,hz,miss,old⟩ :=
    data_of_failure nonpos free (by norm_num : (0:ℤ)<4) (bad 4 (by norm_num) (by norm_num))
  obtain ⟨m0,m1,m2,m3⟩ := first_four_exclusions hk miss
  have he : (z=2 ∧ d=1) ∨ (z=3 ∧ d=1) ∨ (z=3 ∧ d=2) := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact extract_row (m := 2) hd (by omega) (by norm_num) (by norm_num) old
  · exact extract_row (m := 3) hd (by omega) (by norm_num) (by norm_num) old
  · exact (noOdd (extract_row (m := 2) hd (by omega) (by norm_num) (by norm_num) old)).elim

/-- In four of the six residue classes of lengths, a single new hole suffices
in the next four positions of every progression-free interval. -/
theorem one_hole_four {k : ℕ} (hk : 3 ≤ k)
    (residue : k%6=0 ∨ k%6=1 ∨ k%6=2 ∨ k%6=5)
    {S : Set ℤ} (nonpos : ∀ x ∈ S, x ≤ 0) (free : Free k S) :
    ∃ h : ℤ, 1 ≤ h ∧ h ≤ 4 ∧ Free (k+1) (extend S h) := by
  classical
  by_contra! impossible
  obtain ⟨even, run, three⟩ := three_rows hk nonpos free impossible
  apply free
  by_cases two : k%3=2
  · refine ⟨0, 2, by norm_num, ?_⟩
    intro j hj
    by_cases small : j < k-1
    · simpa using even j small
    · let t := (2*j-2)/3
      have ht : t < k-1 := by dsimp [t]; omega
      have he : 2+3*t=2*j := by dsimp [t]; omega
      have hc : (2:ℤ)+3*(t:ℤ)=2*(j:ℤ) := by exact_mod_cast he
      convert three t ht using 1
      omega
  · refine ⟨0, 1, by norm_num, ?_⟩
    intro j hj
    by_cases small : j < k-2
    · simpa using run j small
    by_cases parity : j%2=0
    · have h := even (j/2) (by omega)
      convert h using 1
      omega
    · let t := (j-2)/3
      have hjmod : j%3=2 := by omega
      have lt : t < k-1 := by dsimp [t]; omega
      have he : 2+3*t=j := by dsimp [t]; omega
      have hc : (2:ℤ)+3*(t:ℤ)=(j:ℤ) := by exact_mod_cast he
      convert three t lt using 1
      omega

end KoaOkano.FourPointExtension
