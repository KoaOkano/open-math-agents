import OMAStatements.S_oeis_a119486

/-!
A forbidden subset is certified by recording the count modulo a short common modulus.
A marker in the circle represents an arbitrary consecutive block of other children.
Only the length of that block modulo the chosen modulus enters the certificate.
Jan Fricke and Gerhard Woeginger posed this problem. Fricke gave the nine-child witness.
https://oeis.org/A119486
-/
-- Credit: @KoaOkano

namespace OMA.R_oeis_a119486_R1

open OMA.S_oeis_a119486

private abbrev Word := List (Option ℕ)

/-- A marker represents a block containing no member of the candidate subset. -/
private def expand (gap : List ℕ) (w : Word) : List ℕ :=
  w.flatMap (fun a => a.elim gap List.singleton)

private theorem expand_nil (gap : List ℕ) : expand gap [] = [] := rfl
private theorem expand_some (gap : List ℕ) (x : ℕ) (w : Word) :
    expand gap (some x :: w) = x :: expand gap w := rfl
private theorem expand_none (gap : List ℕ) (w : Word) :
    expand gap (none :: w) = gap ++ expand gap w := rfl
private theorem expand_append (gap : List ℕ) (a b : Word) :
    expand gap (a ++ b) = expand gap a ++ expand gap b := List.flatMap_append

private def span (b : ℕ) : Word → ℕ
  | [] => 0
  | none :: w => b + span b w
  | some _ :: w => 1 + span b w

private theorem span_mod {b M : ℕ} {gap : List ℕ} (hg : gap.length ≡ b [MOD M]) (w : Word) :
    (expand gap w).length ≡ span b w [MOD M] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => simpa only [expand_none, List.length_append, span] using hg.add ih
    | some x =>
      simpa only [expand_some, List.length_cons, span, Nat.add_comm 1] using
        ih.add (Nat.ModEq.refl 1)

private theorem selected_split {gap : List ℕ} {S : Finset ℕ}
    (skip : ∀ a ∈ gap, a ∉ S) (w : Word) (i : ℕ) (hi : i < (expand gap w).length)
    (hs : (expand gap w).getD i 0 ∈ S) :
    ∃ pre x post, w = pre ++ some x :: post ∧ i = (expand gap pre).length ∧ x ∈ S := by
  induction w generalizing i with
  | nil => simp [expand] at hi
  | cons a w ih =>
    cases a with
    | some x =>
      cases i with
      | zero => exact ⟨[],x,w,rfl,rfl,hs⟩
      | succ i =>
        rw [expand_some, List.getD_cons_succ] at hs
        obtain ⟨u,y,v,hu,hi',hy⟩ := ih i (by simpa only [expand_some, List.length_cons,
          Nat.succ_lt_succ_iff] using hi) hs
        exact ⟨some x :: u,y,v,by simp [hu],by simp [expand_some,hi'],hy⟩
    | none =>
      rw [expand_none] at hi hs
      by_cases inside : i < gap.length
      · rw [List.getD_append _ _ _ _ inside, List.getD_eq_getElem _ _ inside] at hs
        exact (skip _ (List.getElem_mem inside) hs).elim
      · have hle : gap.length ≤ i := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle,
          ← List.getD_eq_getElem?_getD] at hs
        rw [List.length_append] at hi
        obtain ⟨u,y,v,hu,hi',hy⟩ := ih (i-gap.length) (by omega) hs
        exact ⟨none :: u,y,v,by simp [hu],by simp only [expand_none, List.length_append]; omega,hy⟩

/-- Enumerate possible initial removals, testing a necessary count congruence at each one. -/
private def possible (S : Finset ℕ) (M b key : ℕ) : ℕ → Word → Bool
  | 0, _ => true
  | h + 1, w => (List.range w.length).any fun t =>
    match w[t]? with
    | some (some x) =>
      let d := (span b w).gcd M
      decide (x ∈ S) && (span b (w.take t) % d == key % d) &&
        possible S M b key h (w.drop (t+1) ++ w.take t)
    | _ => false

private theorem possible_of_play {S : Finset ℕ} {M b key k : ℕ} {gap : List ℕ}
    (skip : ∀ a ∈ gap, a ∉ S) (hg : gap.length ≡ b [MOD M])
    (hk : k-1 ≡ key [MOD M]) (h fuel : ℕ) (w : Word)
    (hf : h ≤ fuel) (hw : h ≤ (expand gap w).length)
    (play : ∀ x ∈ (elimOrder k fuel (expand gap w)).take h, x ∈ S) :
    possible S M b key h w = true := by
  induction h generalizing fuel w with
  | zero => rfl
  | succ h ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let L := expand gap w
      let i := (k-1) % L.length
      have hpos : 0 < L.length := by change 0 < (expand gap w).length; omega
      have hi : i < L.length := Nat.mod_lt _ hpos
      have hne : L ≠ [] := List.ne_nil_of_length_pos hpos
      change ∀ x ∈ (elimOrder k (f+1) L).take (h+1), x ∈ S at play
      rw [elimOrder, if_neg hne] at play
      change ∀ x ∈ L.getD i 0 :: (elimOrder k f (L.drop (i+1) ++ L.take i)).take h, x ∈ S at play
      obtain ⟨u,x,v,hword,hindex,hx⟩ := selected_split skip w i hi (play _ List.mem_cons_self)
      let d := (span b w).gcd M
      have dM : d ∣ M := Nat.gcd_dvd_right _ _
      have dL : d ∣ L.length := ((span_mod hg w).dvd_iff dM).2 (Nat.gcd_dvd_left _ _)
      have residue : span b u ≡ key [MOD d] :=
        ((((span_mod hg u).symm.of_dvd dM).trans (hindex ▸ (Nat.mod_modEq (k-1) L.length).of_dvd dL))).trans
          (hk.of_dvd dM)
      have repr : L = expand gap u ++ x :: expand gap v := by
        change expand gap w = _
        rw [hword,expand_append,expand_some]
      have rotate : L.drop (i+1) ++ L.take i = expand gap (v++u) := by
        rw [repr,hindex,List.take_left,List.drop_length_add_append,expand_append]
        rfl
      have nextPlay : ∀ a ∈ (elimOrder k f (expand gap (v++u))).take h, a ∈ S := by
        intro a ha
        exact play a (by rw [rotate]; exact List.mem_cons_of_mem _ ha)
      have nextLen : h ≤ (expand gap (v++u)).length := by
        change h+1 ≤ L.length at hw
        rw [repr,List.length_append,List.length_cons] at hw
        rw [expand_append,List.length_append]
        omega
      have next := ih f (v++u) (by omega) nextLen nextPlay
      rw [possible,List.any_eq_true]
      refine ⟨u.length, List.mem_range.mpr (by rw [hword]; simp), ?_⟩
      subst w
      simp only [List.getElem?_append_right (Nat.le_refl u.length), Nat.sub_self,
        List.getElem?_cons_zero,List.take_left,List.drop_length_add_append,List.drop_succ_cons,
        List.drop_zero,decide_eq_true hx, Bool.true_and]
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr residue,next⟩

private def initial (K : ℕ) : Word := (List.range' 1 K).map some ++ [none]

private theorem expand_labels (gap xs : List ℕ) :
    expand gap (xs.map some) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,expand_some,ih]

/-- A finite search on the short circle rules out the subset for every matching gap length. -/
private theorem forbidden {S : Finset ℕ} {n K M b : ℕ} (hK : K ≤ n) (hM : 0 < M)
    (members : S ⊆ Finset.Icc 1 K) (hsize : S.card ≤ K)
    (hgap : (n-K) % M = b)
    (cert : ∀ v : Fin M, possible S M b v.val S.card (initial K) = false) :
    ¬ Generated n S := by
  rintro ⟨k,_,heq⟩
  let gap := List.range' (1+K) (n-K)
  have gapLen : gap.length = n-K := by simp [gap]
  have skip : ∀ a ∈ gap, a ∉ S := by
    intro a ha hs
    obtain ⟨j,_,hj⟩ := List.mem_range'.1 ha
    have := (Finset.mem_Icc.1 (members hs)).2
    omega
  have repr : expand gap (initial K) = List.range' 1 n := by
    rw [initial,expand_append,expand_labels,expand_none,expand_nil,List.append_nil]
    change List.range' 1 K ++ List.range' (1+K) (n-K) = List.range' 1 n
    simpa only [Nat.one_mul, Nat.add_sub_of_le hK] using
      (List.range'_append_1 (s := 1) (m := K) (n := n-K))
  let v : Fin M := ⟨(k-1)%M,Nat.mod_lt _ hM⟩
  have hg : gap.length ≡ b [MOD M] := by
    rw [gapLen,← hgap]
    exact (Nat.mod_modEq _ _).symm
  have play := possible_of_play skip hg (show k-1 ≡ v.val [MOD M] from (Nat.mod_modEq _ _).symm)
    S.card n (initial K) (hsize.trans hK) (by rw [repr,List.length_range']; exact hsize.trans hK)
    (by rw [repr]; intro x hx; rw [← heq]; exact List.mem_toFinset.mpr hx)
  rw [cert v] at play
  contradiction

private theorem inSequence {S : Finset ℕ} {n K M b : ℕ} (hK : K ≤ n) (hpos : 1 ≤ n)
    (hM : 0 < M) (members : S ⊆ Finset.Icc 1 K) (size : S.card ≤ K)
    (hg : (n-K)%M = b)
    (cert : ∀ v : Fin M, possible S M b v.val S.card (initial K) = false) :
    InA119486 n := by
  exact ⟨hpos, S, fun x hx => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (members hx)).1,
    (Finset.mem_Icc.1 (members hx)).2.trans hK⟩, forbidden hK hM members size hg cert⟩

/-- Fricke's obstruction on nine children persists throughout this progression. -/
theorem odd_multiple_three {n : ℕ} (hn : 7 ≤ n) (hr : n%6 = 3) : InA119486 n := by
  apply inSequence (S := {3,4,6,7}) (K := 7) (M := 6) (b := 2)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  decide

/-- A second four-element obstruction covers even multiples of three. -/
theorem even_multiple_three {n : ℕ} (hn : 7 ≤ n) (hr : n%6 = 0) : InA119486 n := by
  apply inSequence (S := {1,3,5,7}) (K := 7) (M := 6) (b := 5)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  decide

theorem multiples_of_three {n : ℕ} (hn : 7 ≤ n) (h3 : 3 ∣ n) : InA119486 n := by
  rcases (show n%6 = 0 ∨ n%6 = 3 by omega) with e | e
  · exact even_multiple_three hn e
  · exact odd_multiple_three hn e

private theorem four_mod_twelve {n : ℕ} (hn : 18 ≤ n) (hr : n % 12 = 4) : InA119486 n := by
  apply inSequence (S := {1,5,11,15,18}) (K := 18) (M := 12) (b := 10)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

private theorem five_mod_thirty {n : ℕ} (hn : 25 ≤ n) (hr : n % 30 = 5) : InA119486 n := by
  apply inSequence (S := {4,6,10,15,16,25}) (K := 25) (M := 30) (b := 10)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

private theorem ten_mod_thirty {n : ℕ} (hn : 24 ≤ n) (hr : n % 30 = 10) : InA119486 n := by
  apply inSequence (S := {2,9,14,15,21,24}) (K := 24) (M := 30) (b := 16)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

private theorem twenty_mod_thirty {n : ℕ} (hn : 16 ≤ n) (hr : n % 30 = 20) : InA119486 n := by
  apply inSequence (S := {1,3,6,11,13,16}) (K := 16) (M := 30) (b := 4)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

private theorem twentyfive_mod_thirty {n : ℕ} (hn : 31 ≤ n) (hr : n % 30 = 25) : InA119486 n := by
  apply inSequence (S := {4,5,7,10,25,31}) (K := 31) (M := 30) (b := 24)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

private theorem twentyfive_mod_sixty {n : ℕ} (hn : 11 ≤ n) (hr : n % 60 = 25) : InA119486 n := by
  apply inSequence (S := {1,2,4,6,7,11}) (K := 11) (M := 60) (b := 14)
    hn (by omega) (by decide) (by decide) (by decide) (by omega)
  set_option maxRecDepth 10000 in decide

/-- Every multiple of five beyond ten has a forbidden subset. -/
theorem multiples_of_five {n : ℕ} (hn : 10 < n) (h5 : 5 ∣ n) : InA119486 n := by
  by_cases h3 : 3 ∣ n
  · exact multiples_of_three (by omega) h3
  have hr : n % 30 = 5 ∨ n % 30 = 10 ∨ n % 30 = 20 ∨ n % 30 = 25 := by omega
  rcases hr with e | e | e | e
  · exact five_mod_thirty (by omega) e
  · exact ten_mod_thirty (by omega) e
  · exact twenty_mod_thirty (by omega) e
  · by_cases hsmall : n = 25
    · subst n; exact twentyfive_mod_sixty (by decide) (by decide)
    · exact twentyfive_mod_thirty (by omega) e

/-- Odd circles still to be considered have no factor three or five. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → Odd p → p ∣ n → 2*p < n →
  ¬ 3 ∣ n → ¬ 5 ∣ n → Odd n → InA119486 n

/-- Even circles still to be considered also avoid the progression four modulo twelve. -/
def H2 : Prop := ∀ n p : ℕ, p.Prime → Odd p → p ∣ n → 2*p < n →
  ¬ 3 ∣ n → ¬ 5 ∣ n → Even n → n % 12 ≠ 4 → InA119486 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119486.main := by
  intro oddCase evenCase n p hp ho hd hlarge
  have hge : 3 ≤ p := by have := hp.two_le; obtain ⟨a,ha⟩ := ho; omega
  by_cases h3 : 3 ∣ n
  · exact multiples_of_three (by omega) h3
  by_cases h5 : 5 ∣ n
  · apply multiples_of_five _ h5
    by_contra! small
    obtain ⟨t,ht⟩ := ho
    have : p = 3 := by omega
    exact h3 (this ▸ hd)
  rcases Nat.even_or_odd n with he | he
  · by_cases h4 : n%12 = 4
    · apply four_mod_twelve _ h4
      by_contra! hl
      have hn : n = 16 := by omega
      subst n
      exact (show ∀ p : Fin 9, p.val.Prime → Odd p.val → p.val ∣ 16 → False by decide)
        ⟨p,by omega⟩ hp ho hd
    · exact evenCase n p hp ho hd hlarge h3 h5 he h4
  · exact oddCase n p hp ho hd hlarge h3 h5 he

end OMA.R_oeis_a119486_R1
