import OMAStatements.S_mo_481671

/-!
Four ballots on fourteen objects give a counterexample. Write the objects
as aᵢ, bᵢ for i in the seven-point Fano plane. Orient each line cyclically.
Every ballot puts aᵢ before bⱼ on each oriented edge i → j. For each i at
least two ballots put bᵢ before aᵢ. A covering pair must therefore assign
each i to a ballot that puts bᵢ first. Some line is monochromatic, forcing
a strict cycle in that ballot.
-/

namespace MajorityCounterexample

open OMA.S_mo_481671

private abbrev V := Fin 7
private abbrev P := Equiv.Perm (Fin 14)

private def a (i : V) : Fin 14 := ⟨i.val, by omega⟩
private def b (i : V) : Fin 14 := ⟨7 + i.val, by omega⟩

/-- The oriented lines are (i, next i, last i) in cyclic order. -/
private def nxt : V → V := ![3, 2, 3, 4, 5, 6, 0]
private def lst : V → V := ![1, 4, 5, 6, 0, 1, 2]

private def equiv (f g : Fin 14 → Fin 14) (h : ∀ i, g (f i) = i)
    (k : ∀ i, f (g i) = i) : P := ⟨f, g, h, k⟩

/-- The first vector of each ballot gives the position of each object.
The second gives its inverse, the objects in increasing ballot order. -/
private def ballots : List P :=
  [(equiv ![4, 0, 6, 8, 10, 1, 2, 3, 11, 5, 7, 9, 12, 13] ![1, 5, 6, 7, 0, 9, 2, 10, 3, 11, 4, 8, 12, 13] (by decide +kernel) (by decide +kernel)),
   (equiv ![8, 4, 10, 0, 1, 6, 2, 7, 3, 9, 11, 12, 5, 13] ![3, 4, 6, 8, 1, 12, 5, 7, 0, 9, 2, 10, 11, 13] (by decide +kernel) (by decide +kernel)),
   (equiv ![0, 9, 1, 7, 2, 3, 5, 10, 8, 11, 6, 12, 13, 4] ![0, 2, 4, 5, 13, 6, 10, 3, 8, 1, 7, 9, 11, 12] (by decide +kernel) (by decide +kernel)),
   (equiv ![0, 1, 2, 3, 5, 7, 10, 11, 12, 8, 13, 4, 6, 9] ![0, 1, 2, 3, 11, 4, 12, 5, 9, 13, 6, 7, 8, 10] (by decide +kernel) (by decide +kernel))]

private theorem unanimous : ∀ i : V,
    multiplicity ballots (a i) (b (nxt i)) = 2 ∧
    multiplicity ballots (a (nxt i)) (b (lst i)) = 2 ∧
    multiplicity ballots (a (lst i)) (b i) = 2 := by decide +kernel

private theorem reverse_votes : ∀ i : V, 1 ≤ multiplicity ballots (b i) (a i) := by
  decide +kernel

private theorem monochrome : ∀ c : V → Bool,
    ∃ i : V, c i = c (nxt i) ∧ c i = c (lst i) := by
  decide +kernel

private theorem both (p q : P) (x y : Fin 14) (h : 2 ≤ multiplicity [p,q] x y) :
    p x < p y ∧ q x < q y := by
  by_cases e : x = y
  · simp [OMA.S_mo_481671.multiplicity, e] at h
  · by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
      simp [OMA.S_mo_481671.multiplicity, e, hp, hq] at *

private theorem one (p q : P) (x y : Fin 14) (h : 1 ≤ multiplicity [p,q] x y) :
    p x < p y ∨ q x < q y := by
  by_cases e : x = y
  · simp [OMA.S_mo_481671.multiplicity, e] at h
  · by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
      simp [OMA.S_mo_481671.multiplicity, e, hp, hq] at *

private theorem no_cycle (r : P) (i : V)
    (arcs : r (a i) < r (b (nxt i)) ∧ r (a (nxt i)) < r (b (lst i)) ∧
      r (a (lst i)) < r (b i))
    (hi : r (b i) < r (a i)) (hj : r (b (nxt i)) < r (a (nxt i)))
    (hk : r (b (lst i)) < r (a (lst i))) : False :=
  (lt_irrefl _) (hi.trans (arcs.1.trans (hj.trans (arcs.2.1.trans (hk.trans arcs.2.2)))))

theorem result : ¬ (type_of% @OMA.S_mo_481671.main) := by
  intro claim
  obtain ⟨p, q, cover⟩ := claim 14 (by decide) ballots (by decide +kernel)
  let c (i : V) := decide (p (b i) < p (a i))
  obtain ⟨i, h₁, h₂⟩ := monochrome c
  obtain ⟨u, v, w⟩ := unanimous i
  have ab := both p q _ _ (u ▸ cover (a i) (b (nxt i)))
  have bc := both p q _ _ (v ▸ cover (a (nxt i)) (b (lst i)))
  have ca := both p q _ _ (w ▸ cover (a (lst i)) (b i))
  have hq (j : V) (h : c j = false) : q (b j) < q (a j) := by
    have hp : ¬ p (b j) < p (a j) := of_decide_eq_false h
    exact (one p q _ _ ((reverse_votes j).trans (cover (b j) (a j)))).resolve_left hp
  cases hi : c i with
  | false =>
    exact no_cycle q i ⟨ab.2, bc.2, ca.2⟩ (hq i hi) (hq _ (h₁.symm.trans hi))
      (hq _ (h₂.symm.trans hi))
  | true =>
    exact no_cycle p i ⟨ab.1, bc.1, ca.1⟩ (of_decide_eq_true hi)
      (of_decide_eq_true (h₁.symm.trans hi)) (of_decide_eq_true (h₂.symm.trans hi))

end MajorityCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481671.main) :=
  MajorityCounterexample.result
