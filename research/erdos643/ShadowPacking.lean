import Mathlib

/-!
# Affine copies of a three-uniform family with unique disjoint edge unions

The finite seed in this file was exhibited and formalized by HBreitkreutz in
Left to Solve notes 151608 and 160458. We give a preservation theorem for
affine copies, including when the copies intersect, so the difference between
the number of triples and the size of their pair-shadow can grow quadratically.
-/

namespace KoaOkano.ShadowPacking

/-- Common links of two distinct vertices contain no disjoint pair of edges.
For a simple three-uniform family this forbids two distinct partitions of
the same six vertices as two disjoint triples. -/
def IntersectingLinks {V : Type*} (T : V → V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → ∀ a b, T x a b → T y a b →
    ∀ c d, T x c d → T y c d → a=c ∨ a=d ∨ b=c ∨ b=d

variable {V K : Type*} [Field K]

private def onLine (coord : V → K) (s t : K) (X : V × K) :=
  X.2 = s*coord X.1+t

/-- An edge is the graph of an affine function on a base triple. -/
def AffineTriple (coord : V → K) (T : V → V → V → Prop) (X A B : V × K) : Prop :=
  T X.1 A.1 B.1 ∧ ∃ s t, onLine coord s t X ∧ onLine coord s t A ∧ onLine coord s t B

private theorem lines_equal {coord : V → K} {s t u v : K} {A B : V × K}
    (ab : coord A.1 ≠ coord B.1) (a₁ : onLine coord s t A) (b₁ : onLine coord s t B)
    (a₂ : onLine coord u v A) (b₂ : onLine coord u v B) : s=u ∧ t=v := by
  have ha := a₁.symm.trans a₂
  have hb := b₁.symm.trans b₂
  have h : (s-u)*(coord A.1-coord B.1)=0 := by linear_combination ha-hb
  have slopes := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ab))
  exact ⟨slopes, by simpa [slopes] using ha⟩

private theorem line_ext {coord : V → K} {s t : K} {X Y : V × K}
    (hx : onLine coord s t X) (hy : onLine coord s t Y) (eqn : X.1 = Y.1) : X=Y := by
  apply Prod.ext eqn
  exact hx.trans ((congrArg (fun v => s*coord v+t) eqn).trans hy.symm)

private theorem link_line {coord : V ↪ K} {T : V → V → V → Prop}
    (proper : ∀ x a b, T x a b → a ≠ b) {X Y A B : V × K}
    (hx : AffineTriple coord T X A B) (hy : AffineTriple coord T Y A B) :
    ∃ s t, onLine coord s t X ∧ onLine coord s t Y ∧
      onLine coord s t A ∧ onLine coord s t B := by
  obtain ⟨tx,s,t,x₁,a₁,b₁⟩ := hx
  obtain ⟨_,u,v,y₂,a₂,b₂⟩ := hy
  obtain ⟨rfl,rfl⟩ := lines_equal (coord.injective.ne (proper _ _ _ tx)) a₁ b₁ a₂ b₂
  exact ⟨_,_,x₁,y₂,a₁,b₁⟩

/-- Taking all affine copies preserves the forbidden common-link configuration. -/
theorem affine_preserves (coord : V ↪ K) (T : V → V → V → Prop)
    (proper : ∀ x a b, T x a b → a ≠ b) (avoid : IntersectingLinks T) :
    IntersectingLinks (AffineTriple coord T) := by
  intro X Y xy A B xa ya C D xc yc
  obtain ⟨s,t,x₁,y₁,a,b⟩ := link_line proper xa ya
  obtain ⟨u,v,x₂,y₂,c,d⟩ := link_line proper xc yc
  have proj : X.1 ≠ Y.1 := fun eqn => xy (line_ext x₁ y₁ eqn)
  obtain ⟨rfl,rfl⟩ := lines_equal (coord.injective.ne proj) x₁ y₁ x₂ y₂
  rcases avoid _ _ proj _ _ xa.1 ya.1 _ _ xc.1 yc.1 with h|h|h|h
  · exact Or.inl (line_ext a c h)
  · exact Or.inr (Or.inl (line_ext a d h))
  · exact Or.inr (Or.inr (Or.inl (line_ext b c h)))
  · exact Or.inr (Or.inr (Or.inr (line_ext b d h)))

private def onTriple (block : Nat) (x a b : Fin 12) : Bool :=
  block.testBit x.val && block.testBit a.val && block.testBit b.val

/-- Three complete five-vertex blocks, with their three intersections forming
one additional triple. Bits are indexed from zero. -/
def seed (x a b : Fin 12) : Bool :=
  x != a && x != b && a != b &&
    ([59,454,3589,7] : List Nat).any (fun block => onTriple block x a b)

theorem seed_proper (x a b : Fin 12) (mem : seed x a b = true) : a ≠ b := by
  rintro rfl
  simp [seed] at mem

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem seed_intersecting : IntersectingLinks (fun x a b => seed x a b = true) := by
  unfold IntersectingLinks
  decide +kernel

def seedEdges : Finset (Fin 3 → Fin 12) := Finset.univ.filter fun e =>
  e 0 < e 1 ∧ e 1 < e 2 ∧ seed (e 0) (e 1) (e 2) = true

def seedPairs : Finset (Fin 2 → Fin 12) := Finset.univ.filter fun e =>
  e 0 < e 1 ∧ ∃ c : Fin 12, seed (e 0) (e 1) c = true

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem seed_counts : seedEdges.card=31 ∧ seedPairs.card=30 := by decide +kernel

variable {I : Type*}

def liftTuple (coord : V ↪ K) (f : I → V) (st : K × K) (i : I) : V × K :=
  (f i,st.1*coord (f i)+st.2)

/-- Represent configurations by their canonically ordered vertices. Two points
determine the unique line carrying each lifted configuration. -/
noncomputable def liftedTuples [Fintype K] (coord : V ↪ K) (F : Finset (I → V)) :
    Finset (I → V × K) := by
  classical
  exact (F ×ˢ (Finset.univ : Finset (K × K))).image fun z => liftTuple coord z.1 z.2

theorem count_lifts [Fintype K] (coord : V ↪ K) (F : Finset (I → V))
    (nonconstant : ∀ f ∈ F, ∃ i j, f i ≠ f j) :
    (liftedTuples coord F).card = F.card * Fintype.card K ^ 2 := by
  classical
  unfold liftedTuples
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_univ,Fintype.card_prod,pow_two]
  rintro ⟨f,s,t⟩ hf ⟨g,u,v⟩ _ eqn
  have project (i : I) := congrArg (fun k : I → V × K => (k i).1) eqn
  have funEq : f=g := funext project
  subst g
  obtain ⟨i,j,diff⟩ := nonconstant f (Finset.mem_product.mp hf).1
  have height (l : I) := congrArg (fun k : I → V × K => (k l).2) eqn
  have hi : onLine coord u v (liftTuple coord f (s,t) i) := height i
  have hj : onLine coord u v (liftTuple coord f (s,t) j) := height j
  have ab : coord (liftTuple coord f (s,t) i).1 ≠ coord (liftTuple coord f (s,t) j).1 :=
    coord.injective.ne diff
  obtain ⟨rfl,rfl⟩ := lines_equal ab (s:=s) (t:=t) rfl rfl hi hj
  rfl

theorem affine_seed_counts [Fintype K] (coord : Fin 12 ↪ K) :
    (liftedTuples coord seedEdges).card = 31 * Fintype.card K ^ 2 ∧
    (liftedTuples coord seedPairs).card = 30 * Fintype.card K ^ 2 := by
  constructor
  · rw [count_lifts,seed_counts.1]
    intro f hf
    exact ⟨0,1,(Finset.mem_filter.mp hf).2.1.ne⟩
  · rw [count_lifts,seed_counts.2]
    intro f hf
    exact ⟨0,1,(Finset.mem_filter.mp hf).2.1.ne⟩

end KoaOkano.ShadowPacking
