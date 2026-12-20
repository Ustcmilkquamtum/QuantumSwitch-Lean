import QuantumSwitch.Haar.Evaluation
import QuantumSwitch.Haar.Pairing

/-!
# Two right actions on holomorphic polynomials

The same algebraic action describes both the full frame measure and
the right orbit of each fixed matrix. The orbit matrix need not have
full rank.
-/

open MvPolynomial QIT Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K L : Type} [Fintype E] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Nonempty L]

structure Model (E K L : Type) [Fintype E] [Fintype L] [DecidableEq L] [Nonempty L] where
  columns : K ↪ L
  eval : Frame L → Poly E K →ₐ[ℂ] ℂ
  regular : ∀ p, Regular (fun V => eval V p)
  derivative : ∀ i j p, D (columns i) (columns j) (fun V => eval V p) =
    fun V => eval V (R i j p)

def full [DecidableEq E] [Nonempty E] (ι : K ↪ E) : Model E K E where
  columns := ι
  eval V := value (cols ι V)
  regular := regular_evaluate ι
  derivative i j p := D_inside ι p i j

section Orbit
variable [Nonempty K] (W : Matrix E K ℂ)

omit [Fintype E] in
theorem regular_orbit (a : E) (i : K) :
    Regular (fun U : Frame K => (W * U.val) a i) := by
  simp only [Matrix.mul_apply]
  exact Regular.sum _ (fun j _ => (Regular.const _).mul (Regular.entry j i))

omit [Fintype E] in
theorem orbit_deriv (a : E) (l i j : K) (V : Frame K) :
    D i j (fun U => (W * U.val) a l) V = if j = l then (W * V.val) a i else 0 := by
  simp only [Matrix.mul_apply]
  rw [D_sum _ _ _ (F := fun x U => W a x * U.val x l)
    (fun x _ => (Regular.const _).mul (Regular.entry x l))]
  simp_rw [fun x => D_mul i j (Regular.const (W a x)) (Regular.entry x l)]
  by_cases h : j = l <;> simp [h]

def orbit : Model E K K where
  columns := Function.Embedding.refl K
  eval U := value (W * U.val)
  regular p := regular_poly
    (W := fun (U : Frame K) (x : E × K) => (W * U.val) x.1 x.2)
    (fun x => regular_orbit W x.1 x.2) p
  derivative := by
    intro i j p
    funext V
    have he := D_readPoly (W := fun (U : Frame K) (x : E × K) => (W * U.val) x.1 x.2)
      (fun x => regular_orbit W x.1 x.2) p i j V
    rw [Fintype.sum_prod_type] at he
    simp only [orbit_deriv,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at he
    simp only [R_apply,map_sum,map_mul,value_X]
    exact he

end Orbit

namespace Model

variable (M : Model E K L)

section Basic
omit [Fintype K] [DecidableEq K]

def ip (p q : Poly E K) : ℂ := pairing (fun V => M.eval V p) (fun V => M.eval V q)

theorem ip_star (p q : Poly E K) : conj (M.ip p q) = M.ip q p := pairing_swap _ _

theorem ip_add (p q r : Poly E K) : M.ip p (q+r) = M.ip p q + M.ip p r := by
  simp only [ip,map_add]
  exact pairing_add (M.regular _).continuous (M.regular _).continuous (M.regular _).continuous

theorem ip_sub (p q r : Poly E K) : M.ip p (q-r) = M.ip p q - M.ip p r := by
  simp only [ip,map_sub]
  exact pairing_sub (M.regular _).continuous (M.regular _).continuous (M.regular _).continuous

theorem ip_smul (p q : Poly E K) (c : ℂ) : M.ip p (c • q) = c * M.ip p q := by
  simp only [ip,map_smul,smul_eq_mul]
  exact pairing_mul _ _ _

theorem ip_smul_left (p q : Poly E K) (c : ℂ) : M.ip (c • p) q = conj c * M.ip p q := by
  rw [← M.ip_star q (c • p),ip_smul,map_mul,ip_star]

theorem ip_add_left (p q r : Poly E K) : M.ip (p+q) r = M.ip p r + M.ip q r := by
  rw [← M.ip_star r (p+q),ip_add,map_add,ip_star,ip_star]

theorem ip_sum {ι : Type} (p : Poly E K) (s : Finset ι) (q : ι → Poly E K) :
    M.ip p (∑ i ∈ s, q i) = ∑ i ∈ s, M.ip p (q i) := by
  simp only [ip,map_sum]
  exact pairing_sum (M.regular _).continuous s (F := fun i V => M.eval V (q i))
    (fun i _ => (M.regular _).continuous)

theorem ip_R (p q : Poly E K) (i j : K) : M.ip p (R i j q) = M.ip (R j i p) q := by
  unfold ip
  rw [← M.derivative,← M.derivative,pairing_D _ _ (M.regular p) (M.regular q)]

end Basic

omit [DecidableEq K]

theorem ip_square (p q : Poly E K) : M.ip p (square q) = M.ip (square p) q := by
  rw [square_apply,square_apply,← M.ip_star q]
  simp only [ip_sum,map_sum,ip_star]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ip_R,ip_R]

theorem ip_casimir (n : ℕ) (p q : Poly E K) : M.ip p (casimir n q) = M.ip (casimir n p) q := by
  rw [casimir_apply,casimir_apply,← M.ip_star q]
  simp only [ip_smul,ip_sub,map_mul,map_inv₀,map_ofNat,map_sub,map_natCast,ip_star,ip_square]

theorem orthogonal {n : ℕ} {p q : Poly E K} {a b : ℤ}
    (hp : casimir n p = (a : ℂ) • p) (hq : casimir n q = (b : ℂ) • q)
    (hne : a ≠ b) : M.ip p q = 0 := by
  have he := M.ip_casimir n p q
  rw [hp,hq,ip_smul,ip_smul_left,map_intCast] at he
  exact (mul_eq_zero.mp (show ((a : ℂ) - b) * M.ip p q = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hne))

end Model
end QuantumSwitch.Haar
