import Mathlib
import FormalConjectures.ErdosProblems.«142»

/-!
# A finite counterexample to Conjecture 4.3 on mixed van der Waerden numbers

Maran, Reddy, Sharma and Tripathi, *Some results on a class of mixed van der Waerden
numbers*, Rocky Mountain Journal of Mathematics 48 (2018), pp. 885–904,
Conjecture 4.3 on p. 900. https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf

In a colouring that avoids a repeated colour among the first `r-1` colours, the
union of those colour classes contains at most `r-1` exceptional points. Conversely
any such set can be assigned distinct exceptional colours. The remaining colour
must contain a progression. We therefore compute the threshold on the actual
interval [1,N] by enumerating its possible exceptional sets.
-/

namespace KoaOkano.MixedVanDerWaerden

/-- Every choice of fewer than `r` exceptional points leaves a positive-step
`k`-term progression. All indices belong to the interval [1,N]. -/
def Forces (k r N : ℕ) : Prop :=
  ∀ H ∈ (Finset.Icc 1 N).powerset, H.card < r →
    ∃ a ∈ Finset.Icc 1 N, ∃ d ∈ Finset.Icc 1 N,
      ∀ i ∈ Finset.range k, a + i*d ≤ N ∧ a + i*d ∉ H

instance (k r N : ℕ) : Decidable (Forces k r N) := by unfold Forces; infer_instance

/-- The mixed van der Waerden number is the first forcing interval length. -/
noncomputable def w2 (k r : ℕ) : ℕ := sInf {N | Forces k r N}

private theorem forces_mono {k r n N : ℕ} (hn : n ≤ N) (h : Forces k r n) : Forces k r N := by
  intro H _ hcard
  let T := H.filter (fun x => x ∈ Finset.Icc 1 n)
  have ht : T ⊆ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨a, ha, d, hd, hall⟩ := h T (Finset.mem_powerset.mpr ht)
    (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ H)) hcard)
  have incl : Finset.Icc 1 n ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hn
  refine ⟨a, incl ha, d, incl hd, ?_⟩
  intro i hi
  obtain ⟨hupper, hmiss⟩ := hall i hi
  refine ⟨hupper.trans hn, fun hmem => hmiss (Finset.mem_filter.mpr ⟨hmem, ?_⟩)⟩
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans (Nat.le_add_right _ _), hupper⟩

private theorem threshold {k r n : ℕ} (yes : Forces k r (n+1)) (no : ¬ Forces k r n) :
    w2 k r = n+1 := by
  exact (Nat.sInf_upward_closed_eq_succ_iff
    (s := {m : ℕ | Forces k r m}) (fun _ _ h => forces_mono h) n).mpr ⟨yes,no⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

theorem three_four : w2 3 4 = 8 :=
  threshold (n := 7) (by decide +kernel) (by decide +kernel)

theorem four_four : w2 4 4 = 12 :=
  threshold (n := 11) (by decide +kernel) (by decide +kernel)

theorem four_five : w2 4 5 = 14 :=
  threshold (n := 13) (by decide +kernel) (by decide +kernel)

/-- Both upper bounds in the published conjecture fail at the same interior pair. -/
theorem exact_gaps :
    (w2 4 4 : ℤ) - w2 3 4 = 4 ∧ (w2 4 5 : ℤ) - w2 3 4 = 6 := by
  rw [three_four, four_four, four_five]
  decide

/-- Conjecture 4.3 as printed, with signed differences and the largest prime ≤ k. -/
def conjecture43 : Prop :=
  ∀ k r : ℕ, 3 ≤ k → k ≤ r →
    let p := Nat.findGreatest Nat.Prime k
    ((p : ℤ) - 1 ≤ (w2 (k+1) r : ℤ) - w2 k r ∧ (w2 (k+1) r : ℤ) - w2 k r ≤ k) ∧
      ((p : ℤ) ≤ (w2 (k+1) (r+1) : ℤ) - w2 k r ∧ (w2 (k+1) (r+1) : ℤ) - w2 k r ≤ k)

theorem disproof : ¬ conjecture43 := by
  intro h
  have bad : (w2 4 4 : ℤ) - w2 3 4 ≤ 3 := (h 3 4 (by decide) (by decide)).1.2
  rw [exact_gaps.1] at bad
  omega

/-- A positive-step progression with all its terms in the given finite set. -/
private def HasAP (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S

private theorem free_iff {k : ℕ} (hk : 1 < k) (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree k ↔ ¬ HasAP k S := by
  classical
  constructor
  · rintro free ⟨a, d, hd, terms⟩
    let f : ℕ → ℕ := fun i => a + i*d
    let T := (Finset.range k).image f
    have inj : Function.Injective f := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ inj]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact terms i (Finset.mem_range.mp hi)
    have hT : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a, d, ?_, ?_⟩
      · simp [hcard]
      · ext x
        constructor
        · intro hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨i, by exact_mod_cast Finset.mem_range.mp hi, by simp [f]⟩
        · rintro ⟨i, hi, rfl⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by exact_mod_cast hi), by simp [f]⟩
    exact (show ¬ (k : ℕ∞) ≤ 1 by exact_mod_cast hk.not_ge) (free T hsub hT)
  · intro no T hsub ⟨a, d, hcard, heq⟩
    have terms (i : ℕ) (hi : i < k) : a + i*d ∈ S := by
      apply hsub
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : d = 0
    · have ht : T = {a} := by
        rw [heq, hd]
        ext x
        constructor
        · rintro ⟨i, _, rfl⟩
          simp
        · rintro rfl
          exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      simpa [ht] using hcard.symm.le
    · exact (no ⟨a, d, Nat.pos_of_ne_zero hd, terms⟩).elim

private theorem bounds {k N : ℕ} (hk : 1 < k) :
    let sizes := {s : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = s}
    sizes.Nonempty ∧ BddAbove sizes := by
  constructor
  · refine ⟨0, ∅, Finset.empty_subset _, (free_iff hk ∅).mpr ?_, rfl⟩
    rintro ⟨a, d, _, h⟩
    exact Finset.notMem_empty _ (h 0 (by omega))
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS

/-- Exceptional-colour forcing is exactly the hole count in a largest
progression-free subset, with the extremal function from Erdős problem 142. -/
theorem forces_iff {k c N : ℕ} (hk : 1 < k) :
    Forces k c N ↔ _root_.Erdos142.r k N + c ≤ N := by
  classical
  let I := Finset.Icc 1 N
  have hI : I.card = N := by simp [I]
  obtain ⟨hne, hb⟩ := bounds (N := N) hk
  constructor
  · intro force
    obtain ⟨S, hS, free, hcard⟩ := Nat.sSup_mem hne hb
    change S.card = _root_.Erdos142.r k N at hcard
    have minh : c ≤ (I \ S).card := by
      by_contra! lt
      obtain ⟨a, ha, d, hd, terms⟩ :=
        force (I \ S) (Finset.mem_powerset.mpr Finset.sdiff_subset) lt
      apply (free_iff hk S).mp free
      refine ⟨a, d, (Finset.mem_Icc.mp hd).1, ?_⟩
      intro i hi
      obtain ⟨hu, hm⟩ := terms i (Finset.mem_range.mpr hi)
      have hmem : a + i*d ∈ I :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans (Nat.le_add_right _ _), hu⟩
      exact by_contra fun hn => hm (Finset.mem_sdiff.mpr ⟨hmem, hn⟩)
    have hle := Finset.card_le_card hS
    change S.card ≤ I.card at hle
    rw [Finset.card_sdiff_of_subset hS, hI] at minh
    omega
  · intro hforce H hm hH
    have hsub : H ⊆ I := Finset.mem_powerset.mp hm
    have hap : HasAP k (I \ H) := by
      by_contra no
      have free := (free_iff hk _).mpr no
      have hu : (I \ H).card ≤ _root_.Erdos142.r k N :=
        le_csSup hb ⟨I \ H, Finset.sdiff_subset, free, rfl⟩
      rw [Finset.card_sdiff_of_subset hsub, hI] at hu
      omega
    obtain ⟨a, d, hd, terms⟩ := hap
    have ha : a ∈ I := by simpa using (Finset.mem_sdiff.mp (terms 0 (by omega))).1
    have hu := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (terms 1 hk)).1).2
    simp only [one_mul] at hu
    refine ⟨a, ha, d, Finset.mem_Icc.mpr ⟨hd, by omega⟩, ?_⟩
    intro i hi
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp (terms i (Finset.mem_range.mp hi))
    exact ⟨(Finset.mem_Icc.mp inside).2, outside⟩

/-- The mixed van der Waerden number is the first interval whose extremal
progression-free set leaves at least as many holes as there are colours. -/
theorem w2_eq_first {k : ℕ} (hk : 1 < k) (c : ℕ) :
    w2 k c = sInf {N : ℕ | _root_.Erdos142.r k N + c ≤ N} := by
  unfold w2
  congr 1
  ext N
  exact forces_iff hk

end KoaOkano.MixedVanDerWaerden
