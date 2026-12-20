import Accuracy.Blocks.Radial

/-!
# Holomorphic amplitudes for the no-jump transition

Each retained record has m = 0. The physical factors are then either
constant or entries of diag(1,z). Private register multiplicities do
not introduce any dependence on the conjugate of z.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

def Degree (q : ℕ) (f : ℂ → ℂ) :=
  ∃ a : Fin (q+1) → ℂ, ∀ z, f z = ∑ i, a i * z^(i : ℕ)

variable {q d m : ℕ}

theorem Degree.zero (q : ℕ) : Degree q (fun _ => 0) := by
  exact ⟨fun _ => 0, by simp⟩

theorem Degree.power {k : ℕ} (hk : k ≤ q) : Degree q (fun z => z^k) := by
  let i : Fin (q+1) := ⟨k, by omega⟩
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  intro z
  simp [ite_mul,i]

theorem survival_monomial (hd : d ≤ q) (x y : Words d Q) :
    Degree q (fun z => monomial d (survival z) (x,y) ()) := by
  by_cases he : x = y
  · subst y
    let s := Finset.univ.filter fun i => x i ≠ 0
    have hs : s.card ≤ d := by
      simpa using Finset.card_le_univ s
    have ht (z : ℂ) : monomial d (survival z) (x,x) () = z^s.card := by
      have hu (i : Fin d) :
          survival z (x i) (x i) = if x i ≠ 0 then z else 1 := by
        by_cases hi : x i = 0 <;> simp [survival,hi]
      change (∏ i, survival z (x i) (x i)) = _
      simp only [hu,← Finset.prod_filter,Finset.prod_const]
      rfl
    simp only [ht]
    exact Degree.power (hs.trans hd)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have ht (z : ℂ) : monomial d (survival z) (x,y) () = 0 := by
      change (∏ j, survival z (x j) (y j)) = _
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [survival,hi])
    simp only [ht]
    exact Degree.zero q

theorem no_loss_degree {f : RawWord Q m} (hm : m = 0) (hd : d ≤ q)
    (hf : f ∈ Cut.span Q m d) (u : Words m Q) :
    Degree q (fun z => f (survival z) (decay z) u) := by
  subst m
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w,a,b⟩,rfl⟩ := hx
    simp only [Cut.word,power_entry,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact survival_monomial hd a b
  | zero => exact Degree.zero q
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨fun i => a i + b i,by simp [ha,hb,add_mul,Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨fun i => c * a i,by simp [ha,Finset.mul_sum,mul_assoc]⟩

variable {J : Type} [Fintype J] {W : J → Register} {n r : J → ℕ}
  (X : CMatrix Q → CMatrix Q → View Q Q W n)

def amplitude (i : Columns W n) (z : ℂ) := rows (X (survival z) (decay z)) (1,0) i

omit [Fintype J] in
theorem amplitude_degree (h : Cut.Polynomial X r) (hr : ∀ j, r j ≤ q) (i : Columns W n) :
    Degree q (amplitude X i) :=
  no_loss_degree (of_decide_eq_true i.1.property) (hr i.1) (h i.1 1 (0,i.2.2)) i.2.1

theorem transition_eq (z : ℂ) :
    transition (X (survival z) (decay z)) = 2 * ∑ i, ‖amplitude X i z‖^2 := by
  rw [transition,mass_abs,Fintype.sum_prod_type,Fintype.sum_unique]
  simp only [entry_mul,amplitude]

end QuantumSwitch.Accuracy.Blocks
