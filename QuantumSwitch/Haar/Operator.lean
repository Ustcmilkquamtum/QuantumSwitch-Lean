import QuantumSwitch.Haar.Derivative

/-!
# The right matrix-unit operators Dᵢⱼ

The displayed identities concern functions with the indicated uniform
orbit derivatives. The choice function defining D is only used under
those hypotheses.
-/

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {i j : E} {f d a g e b : Frame E → ℂ}

omit [Nonempty E] in
private theorem rotation_flip (i j : E) (t : ℝ) :
    rotation j i false t = rotation i j false (-t) := by
  apply Subtype.ext
  simp only [rotation, generator, Bool.false_eq_true, ite_false, neg_smul, ← smul_neg, neg_sub]

omit [Nonempty E] in
private theorem rotation_swap (i j : E) (t : ℝ) :
    rotation j i true t = rotation i j true t := by
  apply Subtype.ext
  simp [rotation, generator, add_comm]

theorem HasD.reverse (h : HasD i j f d a) : HasD j i f a d := by
  constructor
  · obtain ⟨F,D,hF,hD,hf⟩ := h.real
    refine ⟨fun t => F (-t), -D, ?_, ?_, ?_⟩
    · intro t V
      rw [hF, rotation_flip i j t]
    · intro V
      rw [ContinuousMap.neg_apply, hD, neg_sub]
    · have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
      have hd := hf.scomp_of_eq 0 hn (by simp)
      rw [neg_smul, one_smul] at hd
      exact hd
  · obtain ⟨F,D,hF,hD,hf⟩ := h.imag
    refine ⟨F,D,?_,?_,hf⟩
    · intro t V
      rw [hF, rotation_swap]
    · intro V
      simp [hD, add_comm]

/-- Right derivatives in every matrix-unit direction. -/
def Regular (f : Frame E → ℂ) : Prop := ∀ i j : E, ∃ d a, HasD i j f d a

/-- The complexified derivative along the matrix unit Eᵢⱼ. -/
def D (i j : E) (f : Frame E → ℂ) : Frame E → ℂ :=
  Classical.epsilon (fun d => ∃ a, HasD i j f d a)

theorem HasD.deriv (h : HasD i j f d a) : D i j f = d := by
  obtain ⟨b,hb⟩ : ∃ b, HasD i j f (D i j f) b :=
    Classical.epsilon_spec (show ∃ d a, HasD i j f d a from ⟨d,a,h⟩)
  exact (hb.unique h).1

theorem Regular.hasD (h : Regular f) (i j : E) : HasD i j f (D i j f) (D j i f) := by
  obtain ⟨d,a,hd⟩ := h i j
  rw [hd.deriv, hd.reverse.deriv]
  exact hd

theorem Regular.continuous (h : Regular f) : Continuous f := by
  obtain ⟨i⟩ := (inferInstance : Nonempty E)
  exact (h.hasD i i).continuous

theorem Regular.const (z : ℂ) : Regular (E := E) (fun _ => z) :=
  fun i j => ⟨_,_,HasD.const i j z⟩

theorem Regular.entry (x k : E) : Regular (fun V : Frame E => V.val x k) :=
  fun i j => ⟨_,_,HasD.entry i j x k⟩

theorem Regular.add (h : Regular f) (k : Regular g) : Regular (fun V => f V + g V) :=
  fun i j => ⟨_,_,(h.hasD i j).add (k.hasD i j)⟩

theorem Regular.sub (h : Regular f) (k : Regular g) : Regular (fun V => f V - g V) :=
  fun i j => ⟨_,_,(h.hasD i j).sub (k.hasD i j)⟩

theorem Regular.mul (h : Regular f) (k : Regular g) : Regular (fun V => f V * g V) :=
  fun i j => ⟨_,_,(h.hasD i j).mul (k.hasD i j)⟩

theorem Regular.«conj» (h : Regular f) : Regular (fun V => conj (f V)) :=
  fun i j => ⟨_,_,(h.hasD i j).conj⟩

theorem Regular.sum {ι : Type} (s : Finset ι) {F : ι → Frame E → ℂ}
    (h : ∀ k ∈ s, Regular (F k)) : Regular (fun V => ∑ k ∈ s, F k V) :=
  fun i j => ⟨_,_,HasD.sum s (fun k hk => (h k hk).hasD i j)⟩

@[simp] theorem D_const (i j : E) (z : ℂ) :
    D i j (fun _ => z) = fun _ => 0 := (HasD.const i j z).deriv

@[simp] theorem D_entry (i j x k : E) (V : Frame E) :
    D i j (fun W => W.val x k) V = if j = k then V.val x i else 0 :=
  congrFun (HasD.entry i j x k).deriv V

@[simp] theorem D_conj_entry (i j x k : E) (V : Frame E) :
    D i j (fun W => conj (W.val x k)) V = if i = k then -conj (V.val x j) else 0 := by
  rw [(HasD.entry i j x k).conj.deriv]
  split <;> simp

theorem D_add (i j : E) (h : Regular f) (k : Regular g) :
    D i j (fun V => f V + g V) = fun V => D i j f V + D i j g V :=
  ((h.hasD i j).add (k.hasD i j)).deriv

theorem D_mul (i j : E) (h : Regular f) (k : Regular g) :
    D i j (fun V => f V * g V) = fun V => D i j f V * g V + f V * D i j g V :=
  ((h.hasD i j).mul (k.hasD i j)).deriv

theorem D_conj (i j : E) (h : Regular f) :
    D i j (fun V => conj (f V)) = fun V => -conj (D j i f V) :=
  (h.hasD i j).conj.deriv

theorem D_sum {ι : Type} (i j : E) (s : Finset ι) {F : ι → Frame E → ℂ}
    (h : ∀ k ∈ s, Regular (F k)) :
    D i j (fun V => ∑ k ∈ s, F k V) = fun V => ∑ k ∈ s, D i j (F k) V :=
  (HasD.sum s (fun k hk => (h k hk).hasD i j)).deriv

theorem D_adjoint (i j : E) (h : Regular f) (k : Regular g) :
    (∫ V, conj (f V) * D i j g V ∂unitaryHaarMeasure) =
      ∫ V, conj (D j i f V) * g V ∂unitaryHaarMeasure :=
  (h.hasD i j).integration_by_parts (k.hasD i j)

end QuantumSwitch.Haar
