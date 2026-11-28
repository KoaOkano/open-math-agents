import ShadowPacking
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Connect the common-link criterion to the exact forbidden configuration in Erdős 643. -/

namespace KoaOkano.ShadowPacking

variable {V : Type*} [DecidableEq V]

private theorem rectangle {H : Finset (Finset V)} (P Q R S : Finset V)
    (ab : Disjoint (P∪Q) (R∪S)) (v1 : P∪Q ∈ H) (v2 : R∪S ∈ H)
    (v3 : P∪R ∈ H) (v4 : Q∪S ∈ H) (p2 : P.card=2) (q1 : Q.card=1)
    (r1 : R.card=1) (s2 : S.card=2)
    (avoid : IntersectingLinks (fun x a b => {x,a,b} ∈ H)) : False := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp p2
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp q1
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp r1
  obtain ⟨c,d,_,rfl⟩ := Finset.card_eq_two.mp s2
  have cross := Finset.disjoint_left.mp ab
  have xy : x ≠ y := by rintro rfl; exact @cross x (by simp) (by simp)
  have right (u v w : V) : ({u,v} : Finset V)∪{w} = {w,u,v} := by
    ext z
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have left (w u v : V) : ({w} : Finset V)∪{u,v} = {w,u,v} := by
    ext z
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  rw [right] at v1 v3
  rw [left] at v2 v4
  have na : a ∉ ({y} : Finset V) ∪ {c,d} := @cross a (by simp)
  have nb : b ∉ ({y} : Finset V) ∪ {c,d} := @cross b (by simp)
  rcases avoid x y xy a b v1 v3 c d v4 v2 with h|h|h|h
  · exact na (by simp [h])
  · exact na (by simp [h])
  · exact nb (by simp [h])
  · exact nb (by simp [h])

private theorem split_inter (T U W : Finset V) (sub : T ⊆ U∪W) :
    T∩U ∪ T∩W = T := by
  rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr sub]

private theorem card_partition (T U W : Finset V) (sub : T ⊆ U∪W)
    (dis : Disjoint U W) : (T∩U).card+(T∩W).card=T.card := by
  rw [← Finset.card_union_of_disjoint
    (dis.mono (Finset.inter_subset_right ..) (Finset.inter_subset_right ..)),split_inter _ _ _ sub]

private theorem from_two {H : Finset (Finset V)} (A B C D : Finset V)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H)
    (ab : Disjoint A B) (cd : Disjoint C D) (eqn : A∪B=C∪D)
    (uniform : ∀ U ∈ H,U.card=3) (two : (A∩C).card=2)
    (avoid : IntersectingLinks (fun x a b => {x,a,b} ∈ H)) : False := by
  have sa : A ⊆ C∪D := eqn ▸ Finset.subset_union_left
  have sb : B ⊆ C∪D := eqn ▸ Finset.subset_union_right
  have sc : C ⊆ A∪B := eqn.symm ▸ Finset.subset_union_left
  have sd : D ⊆ A∪B := eqn.symm ▸ Finset.subset_union_right
  have ca := card_partition A C D sa cd
  have cb := card_partition B C D sb cd
  have cc := card_partition C A B sc ab
  rw [Finset.inter_comm C A,Finset.inter_comm C B] at cc
  have a3 := uniform _ ha
  have b3 := uniform _ hb
  have c3 := uniform _ hc
  apply rectangle (A∩C) (A∩D) (B∩C) (B∩D) _ _ _ _ _ two (by omega) (by omega) (by omega) avoid
  · simpa [split_inter A C D sa,split_inter B C D sb] using ab
  · simpa [split_inter A C D sa] using ha
  · simpa [split_inter B C D sb] using hb
  · simpa only [Finset.inter_comm A C,Finset.inter_comm B C,split_inter C A B sc] using hc
  · simpa only [Finset.inter_comm A D,Finset.inter_comm B D,split_inter D A B sd] using hd

/-- Intersecting common links preclude exactly the repeated disjoint unions
used in the canonical finite-hypergraph definition. -/
theorem no_repeated_unions (H : Finset (Finset V)) (uniform : ∀ e ∈ H,e.card=3)
    (avoid : IntersectingLinks (fun x a b => {x,a,b} ∈ H)) : ¬H.HasRepeatedDisjointUnion := by
  rintro ⟨A,ha,B,hb,C,hc,D,hd,ab,cd,eqn,_,_,ac,ad,_,_⟩
  have sa : A ⊆ C∪D := eqn ▸ Finset.subset_union_left
  have h := card_partition A C D sa cd
  have a3 := uniform _ ha
  have nonempty (X Y : Finset V) (sub : A ⊆ X∪Y) (ne : A ≠ Y) (y3 : Y.card=3) :
      0 < (A∩X).card := by
    by_contra! empty
    have emp := Finset.card_eq_zero.mp (by omega : (A∩X).card=0)
    have subs : A ⊆ Y := by
      intro v hv
      rcases Finset.mem_union.mp (sub hv) with hx|hy
      · have mem : v ∈ A∩X := Finset.mem_inter.mpr ⟨hv,hx⟩
        simp [emp] at mem
      · exact hy
    exact ne (Finset.eq_of_subset_of_card_le subs (by omega))
  have p := nonempty C D sa ad (uniform _ hd)
  have q := nonempty D C (by simpa [Finset.union_comm] using sa) ac (uniform _ hc)
  by_cases two : (A∩C).card=2
  · exact from_two A B C D ha hb hc hd ab cd eqn uniform two avoid
  · exact from_two A B D C ha hb hd hc ab cd.symm
      (by simpa [Finset.union_comm D C] using eqn) uniform (by omega) avoid

end KoaOkano.ShadowPacking
