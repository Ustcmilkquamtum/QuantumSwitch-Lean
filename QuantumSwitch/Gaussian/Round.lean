import QuantumSwitch.Gaussian.Products
import QuantumSwitch.Gaussian.Wishart

/-!
# One centered entry of a product Gram matrix

In a round the two outside coordinates are shared by the bra and ket.
The two intermediate coordinates are free. All powers of the input
dimension are kept outside the contractions.
-/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

abbrev Round (K : Type) := K × K × K × K

variable {K R : Type}

def xi (q : Round K) (l : R × R) := ((q.2.2.1,l.1),q.1)
def xo (q : Round K) (l : R × R) := ((q.2.2.2,l.1),q.1)
def yi (q : Round K) (l : R × R) := ((q.2.1,l.2),q.2.2.1)
def yo (q : Round K) (l : R × R) := ((q.2.1,l.2),q.2.2.2)

def jointTerm (z : Draw K R × Draw K R) (l m : R × R) (q : Round K) : ℂ :=
  (conj (z.1 (xi q l)) * z.1 (xo q m)) * (conj (z.2 (yi q l)) * z.2 (yo q m))

variable [Fintype K]

theorem gram_product (z : Draw K R × Draw K R) (l m : R × R) :
    ((drawMap z)ᴴ * drawMap z) l m = ∑ q : Round K, jointTerm z l m q := by
  rw [Matrix.mul_apply]
  simp only [drawMap,Matrix.conjTranspose_apply,Complex.star_def,Haar.productMap,Haar.opBlock,
    Fintype.sum_prod_type,Matrix.of_apply,Matrix.mul_apply,array,map_sum,map_mul,
    jointTerm,xi,xo,yi,yo]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => by ring

variable [DecidableEq K] [DecidableEq R]

def selfTerm (l m : R × R) (q : Round K) :=
  delta (xi q l) (xo q m) * delta (yi q l) (yo q m)

omit [Fintype K] in
theorem selfTerm_apply (l m : R × R) (q : Round K) :
    selfTerm l m q = delta l m * delta q.2.2.1 q.2.2.2 := by
  simp only [selfTerm,xi,xo,yi,yo,delta,Prod.ext_iff]
  split_ifs <;> simp_all

theorem gram_mean (K : Type) [Fintype K] [DecidableEq K] (l m : R × R) :
    (∑ q : Round K, selfTerm l m q) =
      ((Fintype.card K : ℂ)^3 • (1 : Matrix (R × R) (R × R) ℂ)) l m := by
  simp [selfTerm_apply,Fintype.sum_prod_type,delta,Matrix.one_apply,mul_ite]
  split <;> ring

def centeredGram (z : Draw K R × Draw K R) :=
  (drawMap z)ᴴ * drawMap z - (Fintype.card K:ℂ)^3 • (1 : Matrix (R × R) (R × R) ℂ)

theorem centered_entry (z : Draw K R × Draw K R) (l m : R × R) :
    centeredGram z l m = ∑ q, (jointTerm z l m q - selfTerm l m q) := by
  rw [centeredGram,Matrix.sub_apply,gram_product,← gram_mean,Finset.sum_sub_distrib]

end QuantumSwitch.Gaussian
