import Accuracy.Optimal.Moderate.ScalarRates

/-! # Splitting derivatives over the two sets of physical positions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable [NeZero k]

theorem B_absent (m : Pair k) (α : ℝ) (x : Draw k) (u v : Private k) :
    δ (fun y => metricFor 1 α y u v) x (1,m) = 0 := by
  rw [metric_pos]
  simp [δ_amount,δbar_amount,face_zero]

theorem A_absent (m : Pair k) (α : ℝ) (x : Draw k) (u v : Private k) :
    δ (fun y => metricFor 0 α y u v) x (2,m) = 0 ∧
    δbar (fun y => metricFor 0 α y u v) x (2,m) = 0 := by
  rw [metric_pos,metric_neg]
  simp [δ_amount,δbar_amount,face_zero]

omit [NeZero k] in
theorem site_A {t : Fin n} (ht : t ∉ Y) (α : ℝ) (x : Draw k) :
    siteMetric Y α x t = metricFor 0 α x := by
  simp [siteMetric,pairMetrics,ht,metricFor]

omit [NeZero k] in
theorem site_B {t : Fin n} (ht : t ∈ Y) (α : ℝ) (x : Draw k) :
    siteMetric Y α x t = metricFor 1 α x := by
  simp [siteMetric,pairMetrics,ht,metricFor]

omit [NeZero k] in
theorem split_X (hd : Disjoint X Y) (hf : X ∪ Y = Finset.univ) (t : Fin n) :
    t ∈ X ↔ t ∉ Y := by
  have ht : t ∈ X ∨ t ∈ Y := Finset.mem_union.mp (hf.symm ▸ Finset.mem_univ t)
  exact ⟨fun hx => Finset.disjoint_left.mp hd hx,ht.resolve_right⟩

theorem variesV (hd : Disjoint X Y) (hf : X ∪ Y = Finset.univ) (α : ℝ) (x : Draw k)
    (m : Pair k) :
    Varies false (1,m) Y α x (fun _ => X) (fun l => plusA.entry l m)
      (fun l => (α:ℂ) * coord x 0 l) := by
  intro t u v
  by_cases ht : t ∈ Y
  · simp only [direction,Bool.false_eq_true,ite_false,site_B ht,B_absent,split_X hd hf,
      ht,not_true,Finset.sum_const_zero]
  · simp only [direction,Bool.false_eq_true,ite_false,site_A ht,metricV,split_X hd hf,
      ht,not_false_eq_true,ite_true]

theorem variesW (Y : Finset (Fin n)) (α : ℝ) (x : Draw k) (u : Pair k) :
    Varies false (2,u) Y α x (fun _ => Y) (fun l => plusB.entry u l)
      (fun l => (α:ℂ) * conj (coord x 0 l)) := by
  intro t a b
  by_cases ht : t ∈ Y
  · simp only [direction,Bool.false_eq_true,ite_false,site_B ht,metricW,ht,ite_true]
  · simp only [direction,Bool.false_eq_true,ite_false,site_A ht,(A_absent u α x a b).1,
      ht,Finset.sum_const_zero]

theorem variesWbar (Y : Finset (Fin n)) (α : ℝ) (x : Draw k) (u : Pair k) :
    Varies true (2,u) Y α x (fun _ => Y) (fun l => minusB.entry l u)
      (fun l => (α:ℂ) * coord x 0 l) := by
  intro t a b
  by_cases ht : t ∈ Y
  · simp only [direction,ite_true,site_B ht,metricWbar,ht]
  · simp only [direction,ite_true,site_A ht,(A_absent u α x a b).2,
      ht,ite_false,Finset.sum_const_zero]

theorem variesUbar (hd : Disjoint X Y) (hf : X ∪ Y = Finset.univ) (α : ℝ) (x : Draw k)
    (l : Pair k) :
    Varies true (0,l) Y α x (Sum.elim (fun _ => X) (fun _ => Y))
      (Sum.elim (fun m => minusA.entry m l) (fun u => plusB.entry u l))
      (Sum.elim (fun m => (α:ℂ) * conj (coord x 1 m))
        (fun u => (α:ℂ) * coord x 2 u)) := by
  intro t a b
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,direction,ite_true,split_X hd hf]
  by_cases ht : t ∈ Y
  · simp only [site_B ht,metricUbarB,ht,not_true,ite_false,ite_true,
      Finset.sum_const_zero,zero_add]
  · simp only [site_A ht,metricUbarA,ht,not_false_eq_true,ite_true,ite_false,
      Finset.sum_const_zero,add_zero]


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
