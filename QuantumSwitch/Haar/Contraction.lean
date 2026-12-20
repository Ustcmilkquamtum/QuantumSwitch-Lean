import QuantumSwitch.Haar.Energy

/-!
# A conjugate frame entry times a holomorphic coefficient

The unsummed outer row is convenient for diagonalizing the column
operator later. The transverse derivative of a row has just one term.
-/

open QIT Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K]
  (ι : K ↪ E)

def slice (a : E) (f : K → Poly E K) : Func E :=
  fun V => ∑ i, conj (V.val a (ι i)) * evaluate ι (f i) V

def contraction (f : K → E → Poly E K) : Func E :=
  fun V => ∑ i, ∑ a, conj (V.val a (ι i)) * evaluate ι (f i a) V

omit [Nonempty E] in
theorem contraction_rows (f : K → E → Poly E K) :
    contraction ι f = fun V => ∑ a, slice ι a (fun i => f i a) V := by
  funext V
  exact sum_comm

theorem regular_slice (a : E) (f : K → Poly E K) : Regular (slice ι a f) :=
  Regular.sum univ (F := fun i V => conj (V.val a (ι i)) * evaluate ι (f i) V)
    (fun i _ => (Regular.entry _ _).conj.mul (regular_evaluate ι (f i)))

theorem regular_contraction (f : K → E → Poly E K) : Regular (contraction ι f) := by
  rw [contraction_rows]
  exact Regular.sum univ (F := fun a => slice ι a (fun i => f i a))
    (fun _ _ => regular_slice ι _ _)

omit [Nonempty E] in
theorem slice_add (a : E) (f g : K → Poly E K) :
    slice ι a (f + g) = fun V => slice ι a f V + slice ι a g V := by
  funext V
  simp only [slice,Pi.add_apply,evaluate,map_add,mul_add,sum_add_distrib]

omit [Nonempty E] in
theorem slice_smul (a : E) (f : K → Poly E K) (c : ℂ) :
    slice ι a (c • f) = fun V => c * slice ι a f V := by
  funext V
  simp only [slice,Pi.smul_apply,evaluate,map_smul,smul_eq_mul,mul_left_comm,mul_sum]

def strip (a z : E) (p : Poly E K) : Func E :=
  fun V => -(conj (V.val a z)) * evaluate ι p V

omit [Fintype K] in
theorem regular_strip (a z : E) (p : Poly E K) : Regular (strip ι a z p) := by
  have h := (Regular.const (E := E) 0).sub (Regular.entry a z).conj
  simp only [zero_sub] at h
  exact h.mul (regular_evaluate ι p)

variable [DecidableEq K]

theorem D_slice (a : E) (f : K → Poly E K) (i : K) {z : E} (hz : z ∈ unused ι) :
    D (ι i) z (slice ι a f) = strip ι a z (f i) := by
  unfold slice
  rw [D_sum _ _ _ (F := fun u V => conj (V.val a (ι u)) * evaluate ι (f u) V)
    (fun u _ => (Regular.entry _ _).conj.mul (regular_evaluate ι _))]
  funext V
  simp_rw [fun u => D_mul (ι i) z (Regular.entry a (ι u)).conj (regular_evaluate ι (f u)),
    fun u => D_outside ι (f u) (ι i) z ((mem_unused ι).mp hz)]
  simp only [D_conj_entry,ι.injective.eq_iff,mul_zero,add_zero,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,strip]

theorem D_contraction (f : K → E → Poly E K) (i : K) {z : E} (hz : z ∈ unused ι) :
    D (ι i) z (contraction ι f) =
      fun V => ∑ a, strip ι a z (f i a) V := by
  rw [contraction_rows, D_sum _ _ univ (F := fun a => slice ι a (fun u => f u a))
    (fun _ _ => regular_slice _ _ _)]
  simp only [D_slice ι _ _ _ hz]

omit [Fintype K] [DecidableEq K] in
theorem D_strip (a z : E) (p : Poly E K) (i : K) :
    D z (ι i) (strip ι a z p) =
      fun V => conj (V.val a (ι i)) * evaluate ι p V -
        conj (V.val a z) * D z (ι i) (evaluate ι p) V := by
  have he : strip ι a z p =
      fun V => (0 - conj (V.val a z)) * evaluate ι p V := by funext V; simp [strip]
  rw [he,D_mul _ _ ((Regular.const _).sub (Regular.entry _ _).conj) (regular_evaluate _ _),
    D_sub _ _ (Regular.const _) (Regular.entry _ _).conj]
  simp [sub_eq_add_neg]

end QuantumSwitch.Haar
