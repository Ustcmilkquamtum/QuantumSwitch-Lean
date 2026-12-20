import Accuracy.Score.Physical

/-!
# The exact word space of a purified erasure history

An entry is a linear combination of tensor words in K with one copy of
L at every erased input. The word coefficients are independent of K and L.
-/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score
variable {I : Type} {m q : ℕ}

abbrev RawWord (I : Type) (m : ℕ) := CMatrix I → CMatrix I → Words m I → ℂ

def word (t : Words m I × Pairs q I) : RawWord I m :=
  fun K L z => power m L z t.1 * monomial q K t.2 ()

def span (I : Type) (m q : ℕ) : Submodule ℂ (RawWord I m) :=
  Submodule.span ℂ (Set.range (word (I := I) (m := m) (q := q)))

theorem constant_mem (c : ℂ) : (fun _ _ _ => c) ∈ span I 0 0 := by
  let e : Words 0 I := Fin.elim0
  have he : (fun _ _ _ => c) = c • word (e,e,e) := by
    funext K L z
    simp [word, monomial, power_entry]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem span_mul {f : RawWord I m} (h : f ∈ span I m q) (c : ℂ) :
    (fun K L z => f K L z * c) ∈ span I m q := by
  simp only [mul_comm _ c]
  exact Submodule.smul_mem _ c h

theorem span_sum {B : Type} [Fintype B] (f : B → RawWord I m)
    (h : ∀ b, f b ∈ span I m q) :
    (fun K L z => ∑ b, f b K L z) ∈ span I m q := by
  have he : (fun K L z => ∑ b, f b K L z) = ∑ b, f b := by
    funext K L z
    simp [Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun b _ => h b)

theorem span_data {f : RawWord I m} (h : f ∈ span I m q) (i j : I) :
    (fun K L z => f K L z * K i j) ∈ span I m (q+1) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,a,b⟩,rfl⟩ := hx
    have he : (fun K L z => word (u,a,b) K L z * K i j) =
        word (u,Fin.cons i a,Fin.cons j b) := by
      funext K L z
      simp [word, monomial, power_entry, Fin.prod_univ_succ]
      ring
    rw [he]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => simp; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ c hx

theorem span_loss {f : RawWord I m} (h : f ∈ span I m q) (i : I) :
    (fun K L (z : Words (m+1) I) => f K L (fun t => z t.succ) * L (z 0) i)
      ∈ span I (m+1) q := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,a,b⟩,rfl⟩ := hx
    have he : (fun K L (z : Words (m+1) I) =>
        word (u,a,b) K L (fun t => z t.succ) * L (z 0) i) =
        word (Fin.cons i u,a,b) := by
      funext K L z
      simp [word, monomial, power_entry, Fin.prod_univ_succ, mul_comm, mul_assoc]
    rw [he]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => simp; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ c hx

variable [Fintype I] [DecidableEq I]

theorem coefficients (f : I → RawWord I m) (h : ∀ i, f i ∈ span I m q) :
    ∃ H : Branch I m q, ∀ K L i z, recordVector H K L (i,z) () = f i K L z := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i)
  refine ⟨Matrix.of fun iz t => c iz.1 (iz.2,t), ?_⟩
  intro K L i z
  rw [← hc i, recordVector, Matrix.mul_assoc]
  simp [word, Finset.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, Finset.mul_sum, mul_left_comm]

end QuantumSwitch.Accuracy.Cut
