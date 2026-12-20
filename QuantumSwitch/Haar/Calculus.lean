import QuantumSwitch.Haar.Givens

/-!
# Calculus of complexified right derivatives

The two derivative coordinates are Dᵢⱼ and Dⱼᵢ. Complex conjugation
exchanges the coordinates and changes their signs. All the rules below
hold for arbitrary continuously differentiable orbit curves in the
uniform norm, including finite polynomials in the frame entries.
-/

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {i j : E} {p : Bool} {f d a g e b : Frame E → ℂ}

namespace Along

theorem unique (h : Along i j p f d) (h' : Along i j p f e) : d = e := by
  obtain ⟨F,D,hF,hD,hf⟩ := h
  obtain ⟨G,B,hG,hB,hg⟩ := h'
  have e₁ : F = G := by
    funext t
    ext V
    rw [hF,hG]
  subst G
  rw [← funext hD, ← funext hB, hf.unique hg]

omit [Nonempty E] in
theorem congr (h : Along i j p f d) (he : ∀ V, d V = e V) : Along i j p f e :=
  funext he ▸ h

theorem add (h : Along i j p f d) (k : Along i j p g e) :
    Along i j p (fun V => f V + g V) (fun V => d V + e V) := by
  obtain ⟨F,D,hF,hD,hf⟩ := h
  obtain ⟨G,B,hG,hB,hg⟩ := k
  refine ⟨F + G, D + B, ?_, ?_, hf.add hg⟩
  · intro t V
    simp only [Pi.add_apply, ContinuousMap.add_apply, hF, hG]
  · intro V
    simp only [ContinuousMap.add_apply, hD, hB]

theorem mul (h : Along i j p f d) (k : Along i j p g e) :
    Along i j p (fun V => f V * g V) (fun V => d V * g V + f V * e V) := by
  obtain ⟨F,D,hF,hD,hf⟩ := h
  obtain ⟨G,B,hG,hB,hg⟩ := k
  refine ⟨F * G, D * G 0 + F 0 * B, ?_, ?_, hf.mul hg⟩
  · intro t V
    simp only [Pi.mul_apply, ContinuousMap.mul_apply, hF, hG]
  · intro V
    simp [hF, hG, hD, hB]

private def conjugate : C(Frame E, ℂ) →L[ℝ] C(Frame E, ℂ) where
  toFun F := star F
  map_add' := star_add
  map_smul' r F := by simp only [star_smul, star_trivial, RingHom.id_apply]
  cont := continuous_star

theorem «conj» (h : Along i j p f d) :
    Along i j p (fun V => conj (f V)) (fun V => conj (d V)) := by
  obtain ⟨F,D,hF,hD,hf⟩ := h
  refine ⟨conjugate ∘ F, conjugate D, ?_, ?_,
    conjugate.hasFDerivAt.comp_hasDerivAt _ hf⟩
  · intro t V
    change conj (F t V) = _
    rw [hF]
  · intro V
    change conj (D V) = _
    rw [hD]

end Along

/-- The derivative pair in a matrix-unit direction and its reverse. -/
structure HasD (i j : E) (f d a : Frame E → ℂ) : Prop where
  real : Along i j false f (fun V => d V - a V)
  imag : Along i j true f (fun V => Complex.I * (d V + a V))

namespace HasD

omit [Nonempty E] in
theorem continuous (h : HasD i j f d a) : Continuous f := h.real.continuous

theorem unique (h : HasD i j f d a) (h' : HasD i j f e b) : d = e ∧ a = b := by
  have he (V : Frame E) : d V - a V = e V - b V := congrFun (h.real.unique h'.real) V
  have hf (V : Frame E) : d V + a V = e V + b V :=
    mul_left_cancel₀ Complex.I_ne_zero (congrFun (h.imag.unique h'.imag) V)
  constructor <;> funext V
  · linear_combination (he V) / 2 + (hf V) / 2
  · linear_combination (hf V) / 2 - (he V) / 2

omit [Nonempty E] in
theorem congr (h : HasD i j f d a) (hd : ∀ V, d V = e V) (ha : ∀ V, a V = b V) :
    HasD i j f e b := by rwa [← funext hd, ← funext ha]

theorem const (i j : E) (z : ℂ) : HasD i j (fun _ => z) (fun _ => 0) (fun _ => 0) := by
  constructor <;> simpa using Along.const i j _ z

theorem add (h : HasD i j f d a) (k : HasD i j g e b) :
    HasD i j (fun V => f V + g V) (fun V => d V + e V) (fun V => a V + b V) := by
  constructor
  · exact (h.real.add k.real).congr fun _ => by ring
  · exact (h.imag.add k.imag).congr fun _ => by ring

theorem mul (h : HasD i j f d a) (k : HasD i j g e b) :
    HasD i j (fun V => f V * g V)
      (fun V => d V * g V + f V * e V) (fun V => a V * g V + f V * b V) := by
  constructor
  · exact (h.real.mul k.real).congr fun _ => by ring
  · exact (h.imag.mul k.imag).congr fun _ => by ring

theorem const_mul (h : HasD i j f d a) (z : ℂ) :
    HasD i j (fun V => z * f V) (fun V => z * d V) (fun V => z * a V) := by
  simpa using (const i j z).mul h

theorem mul_const (h : HasD i j f d a) (z : ℂ) :
    HasD i j (fun V => f V * z) (fun V => d V * z) (fun V => a V * z) := by
  simpa using h.mul (const i j z)

theorem sub (h : HasD i j f d a) (k : HasD i j g e b) :
    HasD i j (fun V => f V - g V) (fun V => d V - e V) (fun V => a V - b V) := by
  simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem «conj» (h : HasD i j f d a) :
    HasD i j (fun V => conj (f V)) (fun V => -conj (a V)) (fun V => -conj (d V)) := by
  constructor
  · exact h.real.conj.congr fun _ => by rw [map_sub]; ring
  · exact h.imag.conj.congr fun _ => by rw [map_mul, map_add, Complex.conj_I]; ring

theorem sum {ι : Type} (s : Finset ι) {F D A : ι → Frame E → ℂ}
    (h : ∀ k ∈ s, HasD i j (F k) (D k) (A k)) :
    HasD i j (fun V => ∑ k ∈ s, F k V) (fun V => ∑ k ∈ s, D k V)
      (fun V => ∑ k ∈ s, A k V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const i j 0
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- Dᵢⱼ Vₓₖ = δⱼₖ Vₓᵢ. -/
theorem entry (i j x k : E) :
    HasD i j (fun V => V.val x k) (fun V => if j = k then V.val x i else 0)
      (fun V => if i = k then V.val x j else 0) := by
  constructor
  · apply (Along.entry i j false x k).congr
    intro V
    simp only [generator, Bool.false_eq_true, ite_false, Matrix.mul_sub, Matrix.sub_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  · apply (Along.entry i j true x k).congr
    intro V
    simp only [generator, ite_true, Matrix.mul_smul, Matrix.mul_add, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

end HasD
end QuantumSwitch.Haar
