import Mathlib

namespace KoaOkano.FourthPointTransfer

/-- With one cross ratio on all three marked lines, changing to the
fourth transversal reverses the sign of the entire cycle gain. -/
theorem common_cross_ratio (t s : Fin 3 → ℝ) (h : ℝ)
    (apart : ∀ i, t i ≠ 0 ∧ t i ≠ 1 ∧ s i ≠ 0 ∧ s i ≠ 1 ∧ t i ≠ s i)
    (ratio : ∀ i, t i * (1-s i) = h * s i * (1-t i)) :
    (1-t 1) * (t 0 / (1-t 0)) / t 2 =
      -(s 0 / (1-s 0) * ((s 1-t 1)/s 1) * ((1-s 2)/(t 2-s 2))) := by
  have e₁ : s 1-t 1 = (1-h)*s 1*(1-t 1) := by linear_combination -(ratio 1)
  have e₂ : t 2-s 2 = (h-1)*s 2*(1-t 2) := by linear_combination ratio 2
  have cancel :
      (1-t 1)*t 0*(1-s 0)*s 1*(t 2-s 2) +
        s 0*(s 1-t 1)*(1-s 2)*(1-t 0)*t 2 = 0 := by
    calc
      _ = (t 0*(1-s 0))*(s 1*(1-t 1))*(t 2-s 2) +
          (s 0*(1-t 0))*(s 1-t 1)*(t 2*(1-s 2)) := by ring
      _ = 0 := by rw [ratio 0, e₁, e₂, ratio 2]; ring
  have ht₀ : 1-t 0 ≠ 0 := sub_ne_zero.mpr (apart 0).2.1.symm
  have hs₀ : 1-s 0 ≠ 0 := sub_ne_zero.mpr (apart 0).2.2.2.1.symm
  have h₂ : t 2-s 2 ≠ 0 := sub_ne_zero.mpr (apart 2).2.2.2.2
  field_simp [ht₀,hs₀,h₂,(apart 2).1,(apart 1).2.2.1]
  linear_combination cancel

end KoaOkano.FourthPointTransfer


namespace KoaOkano.FourthTransversal

/-- Twice the oriented area of an ordered triangle. -/
def area (p q r : Fin 2 → ℝ) : ℝ :=
  (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0)

/-- The signed area of the fourth-point transversal equals the original
triangle area times the sum of the two barycentric determinant terms.
The polynomial identity also holds for collapsed triangles. -/
theorem area_identity (x y z u v w : Fin 2 → ℝ) (a b c t r : ℝ)
    (ht : t ≠ 0) (hr : 1-r ≠ 0)
    (hu : ∀ i, u i=(1-a)*x i+a*y i)
    (hv : ∀ i, t*v i=(t-b)*x i+b*z i)
    (hw : ∀ i, (1-r)*w i=(c-r)*y i+(1-c)*z i) :
    t*(1-r)*area u v w =
      ((1-a)*b*(r-c)+a*(b-t)*(1-c))*area x y z := by
  have vcoord (i) : v i=((t-b)*x i+b*z i)/t := (eq_div_iff ht).mpr (by linarith [hv i])
  have wcoord (i) : w i=((c-r)*y i+(1-c)*z i)/(1-r) := (eq_div_iff hr).mpr (by linarith [hw i])
  simp only [area,hu,vcoord,wcoord]
  field_simp [ht,hr]
  ring

/-- In a genuine triangle, collinearity of its three fourth marks is
exactly the Menelaus equation for the fourth-point product. -/
theorem collinear_iff (x y z u v w : Fin 2 → ℝ) (a b c t r : ℝ)
    (ht : t ≠ 0) (hr : 1-r ≠ 0) (ha : 1-a ≠ 0) (hb : b ≠ 0) (hc : r-c ≠ 0)
    (triangle : area x y z ≠ 0)
    (hu : ∀ i, u i=(1-a)*x i+a*y i)
    (hv : ∀ i, t*v i=(t-b)*x i+b*z i)
    (hw : ∀ i, (1-r)*w i=(c-r)*y i+(1-c)*z i) :
    area u v w = 0 ↔ a/(1-a)*((b-t)/b)*((1-c)/(r-c)) = -1 := by
  have identity := area_identity x y z u v w a b c t r ht hr hu hv hw
  have equivalent : area u v w = 0 ↔ (1-a)*b*(r-c)+a*(b-t)*(1-c) = 0 := by
    constructor
    · intro vanish
      rw [vanish,mul_zero] at identity
      exact (mul_eq_zero.mp identity.symm).resolve_right triangle
    · intro factors
      rw [factors,zero_mul] at identity
      exact (mul_eq_zero.mp identity).resolve_left (mul_ne_zero ht hr)
  rw [equivalent]
  field_simp [ha,hb,hc]
  constructor <;> intro eqn <;> linear_combination eqn

end KoaOkano.FourthTransversal

namespace KoaOkano.FourthTransversal

/-- With three different cross ratios the entire correction is a product of
one invariant from each carrier. -/
theorem three_cross_ratios (t s h : Fin 3 → ℝ)
    (apart : ∀ i, t i ≠ 0 ∧ t i ≠ 1 ∧ s i ≠ 0 ∧ s i ≠ 1 ∧ t i ≠ s i)
    (ratio : ∀ i, t i*(1-s i) = h i*s i*(1-t i)) :
    (1-t 1)*(t 0/(1-t 0))/t 2 =
      (s 0/(1-s 0)*((s 1-t 1)/s 1)*((1-s 2)/(t 2-s 2))) *
        h 0 / (1-h 1) * ((h 2-1)/h 2) := by
  have oneT i : 1-t i ≠ 0 := sub_ne_zero.mpr (apart i).2.1.symm
  have oneS i : 1-s i ≠ 0 := sub_ne_zero.mpr (apart i).2.2.2.1.symm
  have nh i : h i ≠ 0 := by
    intro vanishes
    have eqn := ratio i
    rw [vanishes,zero_mul,zero_mul] at eqn
    exact (mul_ne_zero (apart i).1 (oneS i)) eqn
  have oneH i : 1-h i ≠ 0 := by
    intro zero
    have eqn := ratio i
    rw [show h i = 1 by linarith,one_mul] at eqn
    exact (apart i).2.2.2.2 (by linarith only [eqn])
  have f₀ : t 0/(1-t 0) = s 0/(1-s 0)*h 0 := by
    field_simp [oneT,oneS]
    linear_combination ratio 0
  have f₁ : 1-t 1 = ((s 1-t 1)/s 1)/(1-h 1) := by
    field_simp [(apart 1).2.2.1,oneH]
    linear_combination ratio 1
  have f₂ : 1/t 2 = ((1-s 2)/(t 2-s 2))*((h 2-1)/h 2) := by
    field_simp [(apart 2).1,sub_ne_zero.mpr (apart 2).2.2.2.2,nh]
    linear_combination ratio 2
  calc
    _ = (t 0/(1-t 0))*(1-t 1)*(1/t 2) := by ring
    _ = _ := by rw [f₀,f₁,f₂]; ring

/-- Collinear fourth marks and a common within-line cross ratio force
the original cycle gain to be one. The hypotheses use the same affine
parameters as the assigned Erdős 101 step. -/
theorem unit_gain_of_collinear (t s : Fin 3 → ℝ) (h : ℝ)
    (apart : ∀ i, t i ≠ 0 ∧ t i ≠ 1 ∧ s i ≠ 0 ∧ s i ≠ 1 ∧ t i ≠ s i)
    (ratio : ∀ i, t i*(1-s i) = h*s i*(1-t i))
    (x y z b c p q r : Fin 2 → ℝ) (triangle : area x y z ≠ 0)
    (collinear : area p q r = 0)
    (hz₂ : ∀ i, z i=(1-t 1)*x i+t 1*b i)
    (hz₃ : ∀ i, z i=(1-t 2)*c i+t 2*y i)
    (hp : ∀ i, p i=(1-s 0)*x i+s 0*y i)
    (hq : ∀ i, q i=(1-s 1)*x i+s 1*b i)
    (hr : ∀ i, r i=(1-s 2)*c i+s 2*y i) :
    (1-t 1)*(t 0/(1-t 0))/t 2 = 1 := by
  have qside i : t 1*q i=(t 1-s 1)*x i+s 1*z i := by rw [hq,hz₂]; ring
  have rside i : (1-t 2)*r i=(s 2-t 2)*y i+(1-s 2)*z i := by rw [hr,hz₃]; ring
  have menelaus := (collinear_iff x y z p q r (s 0) (s 1) (s 2) (t 1) (t 2)
    (apart 1).1 (sub_ne_zero.mpr (apart 2).2.1.symm) (sub_ne_zero.mpr (apart 0).2.2.2.1.symm)
    (apart 1).2.2.1 (sub_ne_zero.mpr (apart 2).2.2.2.2) triangle hp qside rside).mp collinear
  rw [KoaOkano.FourthPointTransfer.common_cross_ratio t s h apart ratio,menelaus,neg_neg]

end KoaOkano.FourthTransversal
