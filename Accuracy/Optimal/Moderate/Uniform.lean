import Accuracy.Optimal.Moderate.Shuffles

/-!
# Compression by a uniform second coordinate

Only two consequences of the partial trace are needed. Distinct values of
the last second coordinate have zero overlap. Its diagonal weights are
all the same with every other coordinate fixed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv Function

variable {n k : ℕ} {G : Type}

def sheet (u : Table n k G) (x : Pairs n k) : G → ℂ := fun z => u (x,z)

theorem sum_fill {A E : Type} [Fintype E] [AddCommMonoid A] (t : Fin n) (f : Words n E → A) :
    ∑ x, f x = ∑ h : ExceptAt t E, ∑ i : E, f (fill t i h) := by
  rw [← (Equiv.funSplitAt t E).symm.sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

variable [Fintype G] {u : Table n k G} {t i : Fin n}

theorem sheet_weight (u : Table n k G) : weight u = ∑ x, weight (sheet u x) :=
  Fintype.sum_prod_type _

theorem sheet_overlap (u v : Table n k G) :
    overlap u v = ∑ x, overlap (sheet u x) (sheet v x) :=
  Fintype.sum_prod_type _

structure UniformAt (t : Fin n) (u : Table n k G) : Prop where
  orthogonal : ∀ x y : Pairs n k, (x t).2 ≠ (y t).2 → overlap (sheet u x) (sheet u y) = 0
  uniform : ∀ (h : ExceptAt t (Pair k)) (a b c : Fin k),
    weight (sheet u (fill t (a,b) h)) = weight (sheet u (fill t (a,c) h))

def matched (t i : Fin n) (u : Table n k G) (x : Pairs n k) : ℝ :=
  if (x t).2 = (x i).2 then weight (sheet u x) else 0

theorem UniformAt.match_sum [NeZero k] (hu : UniformAt t u) (hi : i ≠ t) :
    ∑ x, matched t i u x = (k : ℝ)⁻¹ * weight u := by
  rw [sheet_weight,sum_fill t,sum_fill t (fun x => weight (sheet u x)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let c := (h ⟨i,hi⟩).2
  have hh (b : Fin k) : (fill t (a,b) h i).2 = c := congrArg Prod.snd
    (congrFun (congrArg Prod.snd ((Equiv.funSplitAt t (Pair k)).apply_symm_apply ((a,b),h)))
      ⟨i,hi⟩)
  simp only [matched,fill_self,hh,hu.uniform h a _ c,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (show (k : ℝ) ≠ 0 by exact_mod_cast NeZero.ne k)]

theorem UniformAt.swap_bound [NeZero k] [DecidableEq G] (hu : UniformAt t u)
    (hi : i ≠ t) (whole : Bool) :
    (overlap u (shufRep n k G whole (swap t i) *ᵥ u)).re ≤ (k : ℝ)⁻¹ * weight u := by
  let σ : Pairs n k ≃ Pairs n k := shuf whole (swap t i)
  have he (x : Pairs n k) : sheet (shufRep n k G whole (swap t i) *ᵥ u) x = sheet u (σ x) :=
    funext (fun z => shuf_eval _ _ _ _ _)
  have hs (x : Pairs n k) :
      (overlap (sheet u x) (sheet u (σ x))).re ≤
        (matched t i u x + matched t i u (σ x)) / 2 := by
    have ht : (σ x t).2 = (x i).2 := by simp [σ,shuf,shuffle]
    have hi' : (σ x i).2 = (x t).2 := by simp [σ,shuf,shuffle]
    by_cases h : (x t).2 = (x i).2
    · simpa only [matched,ht,hi',h,ite_true] using overlap_re_le (sheet u x) (sheet u (σ x))
    · rw [hu.orthogonal _ _ (ht.symm ▸ h)]
      simp [matched,ht,hi',h,Ne.symm h]
  rw [sheet_overlap,Complex.re_sum]
  simp_rw [he]
  refine (Finset.sum_le_sum (fun x _ => hs x)).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,σ.sum_comp (matched t i u),hu.match_sum hi]
  exact le_of_eq (by ring)

theorem UniformAt.append [NeZero k] [DecidableEq G] (hu : UniformAt t u)
    {I : Finset (Fin n)} (ht : t ∉ I) {whole : Bool}
    (hw : SymmetricOn (shufRep n k G whole) 1 I u) :
    weight (averaging whole (insert t I) u) ≤ symRate k I.card * weight u :=
  sym_append k (shuf_unitary _ _ _ _) hw ht
    (fun _ hi => hu.swap_bound (fun h => ht (h ▸ hi)) whole)


end QuantumSwitch.Accuracy.Optimal.Moderate
