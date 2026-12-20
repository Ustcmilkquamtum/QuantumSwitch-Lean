import QuantumSwitch.Haar.Operator
import QuantumSwitch.Haar.Columns

/-! # Differentiating polynomial functions of a Haar frame -/

open MvPolynomial Matrix Finset
noncomputable section
namespace QuantumSwitch.Haar

variable {L σ E K : Type} [Fintype L] [DecidableEq L] [Nonempty L]

def readPoly (W : Frame L → σ → ℂ) (p : MvPolynomial σ ℂ) : Frame L → ℂ :=
  fun V => aeval (W V) p

theorem regular_poly {W : Frame L → σ → ℂ} (h : ∀ a, Regular (fun V => W V a))
    (p : MvPolynomial σ ℂ) : Regular (readPoly W p) := by
  unfold readPoly
  induction p using MvPolynomial.induction_on with
  | C z => simpa using Regular.const (E := L) z
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p a hp => simpa only [map_mul,aeval_X] using hp.mul (h a)

theorem D_readPoly [Fintype σ] {W : Frame L → σ → ℂ}
    (h : ∀ a, Regular (fun V => W V a)) (p : MvPolynomial σ ℂ)
    (i j : L) (U : Frame L) :
    D i j (readPoly W p) U =
      ∑ x : σ, D i j (fun V => W V x) U * readPoly W (pderiv x p) U := by
  classical
  induction p using MvPolynomial.induction_on with
  | C z => unfold readPoly; simp
  | add p q hp hq =>
    rw [show readPoly W (p+q) = fun V => readPoly W p V + readPoly W q V from
      funext (fun _ => map_add _ _ _),D_add i j (regular_poly h p) (regular_poly h q)]
    simp only [hp,hq,readPoly,map_add,mul_add,sum_add_distrib]
  | mul_X p a hp =>
    rw [show readPoly W (p * X a) = fun V => readPoly W p V * W V a by
          ext; simp [readPoly],D_mul i j (regular_poly h p) (h a)]
    simp only [hp,pderiv_mul,pderiv_X,Pi.single_apply,readPoly,map_add,map_mul,
      aeval_X,apply_ite (aeval _),map_zero,mul_ite,mul_one,mul_zero,
      mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
    simp [mul_comm]

def value (W : Matrix E K ℂ) : Poly E K →ₐ[ℂ] ℂ := aeval (fun t => W t.1 t.2)

@[simp] theorem value_X (W : Matrix E K ℂ) (a : E) (u : K) : value W (X (a,u)) = W a u :=
  aeval_X _ _

variable [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype K] (ι : K ↪ E)

def cols (V : Frame E) : Matrix E K ℂ := V.val.submatrix id ι

def evaluate (p : Poly E K) : Frame E → ℂ := fun V => value (cols ι V) p

omit [Fintype K] in
theorem regular_evaluate (p : Poly E K) : Regular (evaluate ι p) :=
  regular_poly (W := fun (V : Frame E) (x : E × K) => V.val x.1 (ι x.2))
    (fun x => Regular.entry x.1 (ι x.2)) p

theorem D_evaluate (p : Poly E K) (i j : E) (V : Frame E) :
    D i j (evaluate ι p) V =
      ∑ a, ∑ u, if j = ι u then V.val a i * evaluate ι (pderiv (a,u) p) V else 0 := by
  have he := D_readPoly (W := fun (U : Frame E) (x : E × K) => U.val x.1 (ι x.2))
    (fun _ => Regular.entry _ _) p i j V
  rw [Fintype.sum_prod_type] at he
  simp only [D_entry,ite_mul,zero_mul] at he
  exact he

theorem D_column [DecidableEq K] (p : Poly E K) (z : E) (v : K) (V : Frame E) :
    D z (ι v) (evaluate ι p) V =
      ∑ a, V.val a z * evaluate ι (pderiv (a,v) p) V := by
  simp [D_evaluate,ι.injective.eq_iff]

theorem D_outside (p : Poly E K) (i j : E) (hj : j ∉ Set.range ι) :
    D i j (evaluate ι p) = fun _ => 0 := by
  funext V
  have ht (u) : j ≠ ι u := fun he => hj ⟨u,he.symm⟩
  simp [D_evaluate,ht]

theorem D_inside [DecidableEq K] (p : Poly E K) (u v : K) :
    D (ι u) (ι v) (evaluate ι p) = evaluate ι (R u v p) := by
  funext V
  rw [D_column]
  simp only [R_apply,evaluate,map_sum,map_mul,value_X]
  rfl

end QuantumSwitch.Haar
