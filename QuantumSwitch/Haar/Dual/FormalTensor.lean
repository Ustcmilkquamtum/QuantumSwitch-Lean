import QuantumSwitch.Haar.Dual.PieriPolynomial

/-!
# Exact polynomial identity for symmetrized coefficients

Formal differentiation needs equality in the polynomial ring before
evaluation at an isometry. Here the coefficients are padded on the
right by zero, and symmetrized in both word indices.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K]
  {n : ℕ} (ι : K ↪ T)

def form (M : CMatrix (Words n T)) : Poly T K :=
  ∑ x, ∑ y : Words n K, conj (M x (ι ∘ y)) • mon x y

omit [DecidableEq T] in
theorem form_add (M N : CMatrix (Words n T)) :
    form ι (M + N) = form ι M + form ι N := by
  simp only [form, Matrix.add_apply, map_add, add_smul, sum_add_distrib]

omit [DecidableEq T] in
theorem form_smul (c : ℂ) (M : CMatrix (Words n T)) :
    form ι (c • M) = conj c • form ι M := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, smul_sum]

omit [DecidableEq T] in
theorem form_sum {A : Type} (s : Finset A) (M : A → CMatrix (Words n T)) :
    form ι (∑ i ∈ s, M i) = ∑ i ∈ s, form ι (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, form_add, ih]

omit [DecidableEq T] in
theorem form_degree (M : CMatrix (Words n T)) : (form ι M).IsHomogeneous n :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => homogeneous_smul (mon_homogeneous _ _) _

theorem form_eval {M : CMatrix (Words n T)} (h : Columns ι M) :
    evaluate ι (form ι M) = coeff (rep n) M := by
  funext U
  rw [coeff_apply, sum_comm]
  unfold form evaluate
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  classical
  let e : Words n K ↪ Words n T := ⟨fun y => ι ∘ y, fun _ _ he => (column_unique ι).mp he⟩
  rw [map_sum, selected e _ (by intro y hy; simp [h x y hy])]
  refine sum_congr rfl fun y _ => ?_
  simp [mon, rep_apply, value_X, cols, e]
  rfl

def moveWord (T : Type) (g : Perm (Fin n)) : Perm (Words n T) :=
  Equiv.arrowCongr g.symm (Equiv.refl T)

theorem wires_conj (M : CMatrix (Words n T)) (g : Perm (Fin n)) (x y : Words n T) :
    (wires T n g * M * (wires T n g)ᴴ) x y = M (x ∘ g) (y ∘ g) := by
  rw [Matrix.mul_assoc]
  change (wires T n g *ᵥ fun z => (M * (wires T n g)ᴴ) z y) x = _
  rw [wires_mul, wires_unitary, Matrix.mul_apply]
  simp [wires_apply, mul_ite]
  rfl

theorem symmetric_apply {M : CMatrix (Words n T)} (hc : Symmetric M)
    (g : Perm (Fin n)) (x y : Words n T) : M (x ∘ g) (y ∘ g) = M x y := by
  rw [← wires_conj M g x y, ← (hc g).eq, Matrix.mul_assoc, wires_unitary,
    ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

omit [DecidableEq T] [Fintype T] [Fintype K] in
theorem mon_move (x : Words n T) (y : Words n K) (g : Perm (Fin n)) :
    mon (x ∘ g) (y ∘ g) = mon x y :=
  Fintype.prod_equiv g _ _ fun _ => rfl

theorem form_wires (M : CMatrix (Words n T)) (g : Perm (Fin n)) :
    form ι (wires T n g * M * (wires T n g)ᴴ) = form ι M := by
  rw [form, form]
  refine Fintype.sum_equiv (moveWord T g) _ _ fun x => ?_
  refine Fintype.sum_equiv (moveWord K g) _ _ fun y => ?_
  rw [wires_conj]
  change _ = conj (M (x ∘ g) (ι ∘ (y ∘ g))) • mon (x ∘ g) (y ∘ g)
  rw [mon_move]
  rfl

theorem form_average (M : CMatrix (Words n T)) :
    form ι (average M) = form ι M := by
  simp only [average, form_smul, form_sum, form_wires, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, map_inv₀, map_natCast]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by positivity : (n.factorial : ℂ) ≠ 0)]

theorem tensor_raw {p : Poly T K} (hp : p.IsHomogeneous n) :
    ∃ M : CMatrix (Words n T), Columns ι M ∧ form ι M = p := by
  refine mon_induction (P := fun q => ∃ M : CMatrix (Words n T),
    Columns ι M ∧ form ι M = q) ?_ ?_ ?_ ?_ hp
  · exact ⟨0,fun _ _ _ => rfl,by simp [form]⟩
  · rintro p q ⟨M,hM,rfl⟩ ⟨N,hN,rfl⟩
    exact ⟨M+N,fun x y h => by rw [Matrix.add_apply,hM x y h,hN x y h,zero_add],form_add ι _ _⟩
  · rintro c p ⟨M,hM,rfl⟩
    exact ⟨conj c • M,fun x y h => by rw [Matrix.smul_apply, hM x y h, smul_zero],
      by rw [form_smul,starRingEnd_self_apply]⟩
  · intro x y
    refine ⟨Matrix.single x (ι ∘ y) 1,?_,?_⟩
    · intro a b h
      have hb : ι ∘ y ≠ b := fun e => h ⟨y,e⟩
      simp [hb]
    · classical
      simp [form, Matrix.single_apply, column_unique ι, ite_smul, ite_and, apply_ite]

theorem formal_tensor {p : Poly T K} (hp : p.IsHomogeneous n) :
    ∃ M : CMatrix (Words n T), Columns ι M ∧ Symmetric M ∧ form ι M = p := by
  obtain ⟨M,hM,rfl⟩ := tensor_raw ι hp
  exact ⟨average M,hM.average ι,average_symmetric M,form_average ι M⟩

end QuantumSwitch.Haar.Dual
