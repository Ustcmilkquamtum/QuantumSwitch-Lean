import QuantumSwitch.Haar.Dual.Entry

/-!
# Frobenius adjoint before Haar weighting

The coefficient convention is f(U) = Tr(M† U^⊗n). Thus the Frobenius
pairing of the paper's coefficient for g with its coefficient for f is
Tr(M_f† M_g). Symmetrization preserves this pairing whenever M_f is
symmetric.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  {n : ℕ} (ι : K ↪ T)

def adjoin (M : CMatrix (Words n T)) (a b : T) : CMatrix (Words (n+1) T) :=
  leg.symm (attach M a b)

theorem adjoin_entry (M : CMatrix (Words n T)) (a b c d : T) (x y : Words n T) :
    adjoin M a b (snoc c x) (snoc d y) =
      if (a,b) = (c,d) then M x y else 0 := by
  rw [← leg_apply (adjoin M a b), adjoin, AlgEquiv.apply_symm_apply]
  simp [attach, Matrix.single_apply, ite_mul]

omit [Fintype K] [DecidableEq K] in
theorem adjoin_columns {M : CMatrix (Words n T)} (h : Columns ι M) (a : T) (u : K) :
    Columns ι (adjoin M a (ι u)) := by
  intro x y hy
  obtain ⟨⟨c,x⟩,rfl⟩ := (splitEnd T n).symm.surjective x
  obtain ⟨⟨d,y⟩,rfl⟩ := (splitEnd T n).symm.surjective y
  change adjoin M a (ι u) (snoc c x) (snoc d y) = 0
  rw [adjoin_entry]
  split
  · rename_i he
    have hd : ι u = d := congrArg Prod.snd he
    apply h
    rintro ⟨z,hz⟩
    exact hy ⟨snoc u z,by rw [snoc_map,hd,hz]; rfl⟩
  · rfl

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem mon_snoc (a : T) (u : K) (x : Words n T) (y : Words n K) :
    mon (snoc a x) (snoc u y) = MvPolynomial.X (a,u) * mon x y := by
  rw [mon, Fin.prod_univ_castSucc, snoc_last, snoc_last, mul_comm]
  simp only [snoc_cast,mon]

theorem adjoin_form (M : CMatrix (Words n T)) (a : T) (u : K) :
    form ι (adjoin M a (ι u)) = MvPolynomial.X (a,u) * form ι M := by
  rw [form, ← Equiv.sum_comp (splitEnd T n).symm, Fintype.sum_prod_type]
  have he (x : Words (n+1) T) :
      (∑ y : Words (n+1) K, conj (adjoin M a (ι u) x (ι ∘ y)) • mon x y) =
      ∑ v, ∑ y : Words n K, conj (adjoin M a (ι u) x (ι ∘ snoc v y)) • mon x (snoc v y) := by
    rw [← Equiv.sum_comp (splitEnd K n).symm, Fintype.sum_prod_type]
    rfl
  simp only [he, show ∀ b : T, ∀ x : Words n T, (splitEnd T n).symm (b,x) = snoc b x
    from fun _ _ => rfl, snoc_map, adjoin_entry, Prod.mk.injEq, ι.injective.eq_iff,
    ite_and, apply_ite, map_zero, ite_smul, zero_smul, sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq, mon_snoc, form, Finset.mul_sum, mul_smul_comm]

theorem multiply_form (M : CMatrix (Words n T)) (a : T) (u : K) :
    form ι (average (adjoin M a (ι u))) = MvPolynomial.X (a,u) * form ι M := by
  rw [form_average, adjoin_form]

theorem perm_frob {M : CMatrix (Words n T)} (h : Symmetric M) (N : CMatrix (Words n T))
    (g : Perm (Fin n)) :
    (Mᴴ * (wires T n g * N * (wires T n g)ᴴ)).trace = (Mᴴ * N).trace := by
  have he : (wires T n g)ᴴ * Mᴴ = Mᴴ * (wires T n g)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (h g).eq
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (wires T n g)ᴴ, ← Matrix.mul_assoc,
    he, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc (wires T n g)ᴴ, wires_unitary,
    ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem average_frob {M : CMatrix (Words n T)} (h : Symmetric M) (N : CMatrix (Words n T)) :
    (Mᴴ * average N).trace = (Mᴴ * N).trace := by
  simp only [average, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
    perm_frob h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by positivity : (n.factorial : ℂ) ≠ 0)]

theorem adjoin_frob (M : CMatrix (Words (n+1) T)) (N : CMatrix (Words n T)) (a b : T) :
    (Mᴴ * adjoin N a b).trace = ((pick M a b)ᴴ * N).trace := by
  rw [← leg_trace, map_mul, leg_star, adjoin, AlgEquiv.apply_symm_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, leg_apply, attach, Matrix.kroneckerMap_apply, Matrix.single_apply,
    ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq, pick, Matrix.submatrix_apply]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem frobenius_adjoint {M : CMatrix (Words (n+1) T)} (hc : Symmetric M)
    (N : CMatrix (Words n T)) (a b : T) :
    (Mᴴ * average (adjoin N a b)).trace =
      ((n : ℂ) + 1)⁻¹ * (((((n : ℂ) + 1) • pick M a b)ᴴ) * N).trace := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
  rw [average_frob hc, adjoin_frob, Matrix.conjTranspose_smul, star_add, star_natCast,
    star_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel_left₀ hn]

end QuantumSwitch.Haar.Dual
