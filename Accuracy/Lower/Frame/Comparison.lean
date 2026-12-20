import Accuracy.Lower.Frame.LocalGram

/-!
# Transport of a local order inequality through the unchanged suffix

Two local replacements are compared on the same superposition of
earlier histories. A positive difference of effects factors into an
extra replacement. Its output squared norm is exactly the difference
of the two global scores. All memory and reference systems are arbitrary.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate MatrixOrder Matrix.Norms.L2Operator

variable {T X Y : Register} {n : ℕ} {E R S U : Type}
  [Fintype E] [Fintype R] [Fintype S] [Fintype U]
  [DecidableEq R] [DecidableEq S] [DecidableEq U]

def fromInputs (b : Base T E n) (s : Fin n)
    {H : Type} [AddCommGroup H] [Module ℂ H] (f : Family T E n → R → X → H) :
    Submodule ℂ H :=
  Submodule.span ℂ {w | ∃ A, b.before s.val A ∧ ∃ r x, w = f A r x}

variable {b : Base T E n} {s : Fin n} {c : Comb T X Y n}

section Extend

variable {H K : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  {f : Family T E n → R → X → H} {w : H}

omit [Fintype R] [DecidableEq R] in
theorem extend_inputs (h : w ∈ fromInputs b s f) (g : Family T E n → R → X → K) :
    ∃ z, (w,z) ∈ fromInputs b s (fun A r x => (f A r x,g A r x)) := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨A,hA,r,x,rfl⟩
    exact ⟨g A r x,Submodule.subset_span ⟨A,hA,r,x,rfl⟩⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨z,hz⟩ := hu
    obtain ⟨t,ht⟩ := hv
    exact ⟨z+t, Submodule.add_mem _ hz ht⟩
  | smul a w _ hw =>
    obtain ⟨z,hz⟩ := hw
    exact ⟨a • z, Submodule.smul_mem _ a hz⟩

omit [Fintype R] [DecidableEq R] in
private theorem extend_zero (h : w ∈ fromInputs b s f) (L : H → H → ℂ)
    (hL : ∀ A, b.before s.val A → ∀ B, b.before s.val B → ∀ r t x y,
      L (f A r x) (f B t y) = 0)
    (ha : ∀ u v z, L (u+v) z = L u z + L v z)
    (hb : ∀ u v z, L u (v+z) = L u v + L u z)
    (hc : ∀ a : ℂ, ∀ u v, L (a • u) v = conj a * L u v)
    (hd : ∀ a : ℂ, ∀ u v, L u (a • v) = a * L u v) :
    L w w = 0 := by
  have hx : ∀ u ∈ fromInputs b s f, ∀ v ∈ fromInputs b s f, L u v = 0 := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨A,hA,r,x,rfl⟩
      induction hv using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨B,hB,t,y,rfl⟩
        exact hL A hA B hB r t x y
      | zero => simpa using hd 0 (f A r x) (0 : H)
      | add _ _ _ _ hi hj => rw [hb, hi, hj, add_zero]
      | smul _ _ _ hi => rw [hd, hi, mul_zero]
    | zero => simpa using hc 0 (0 : H) v
    | add _ _ _ _ hi hj => rw [ha, hi, hj, add_zero]
    | smul _ _ _ hi => rw [hc, hi, mul_zero]
  exact hx _ h _ h

end Extend

/-- The two output vectors use identical histories through the previous
slot, with the indicated two rules substituted at this one. -/
def paired (c : Comb T X Y n) (b : Base T E n) (s : Fin n) (F : Rule T E R S)
    (G : Rule T E R U) : Submodule ℂ ((Space c E S → ℂ) × (Space c E U → ℂ)) :=
  fromInputs b s (fun A r x => (insertAt c s F A r x,insertAt c s G A r x))

omit [Fintype R] [DecidableEq R] in
theorem pair_insert {A : Family T E n} (hA : b.before s.val A) (r : R) (x : X)
    (F : Rule T E R S) (G : Rule T E R U) :
    (insertAt c s F A r x,insertAt c s G A r x) ∈ paired c b s F G :=
  Submodule.subset_span ⟨A,hA,r,x,rfl⟩

theorem pair_compare {F : Rule T E R S} {G : Rule T E R U}
    {v : Space c E S → ℂ} {w : Space c E U → ℂ}
    (h : (v,w) ∈ paired c b s F G) {a : ℝ} (D : Rule T E R R)
    (he : effect D = (a : ℂ) • effect G - effect F) : weight v ≤ a * weight w := by
  obtain ⟨z,hz⟩ := extend_inputs h (insertAt c s D)
  let L := fun (x y : ((Space c E S → ℂ) × (Space c E U → ℂ)) × (Space c E R → ℂ)) =>
    (a : ℂ) * overlap x.1.2 y.1.2 - overlap x.1.1 y.1.1 - overlap x.2 y.2
  have h0 : L ((v,w),z) ((v,w),z) = 0 := by
    apply extend_zero hz
    · intro A hA B hB r t x y
      obtain ⟨M,hM⟩ := gram_local c A B s (by
        intro j hj
        rw [hA j (le_of_lt hj), hB j (le_of_lt hj), b.iso])
      have hr : corner (effect D) r t =
          (a : ℂ) • corner (effect G) r t - corner (effect F) r t := by
        rw [he]; rfl
      simp only [L, replace_pair c A B s M hM, hr, map_sub, map_smul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, sub_self]
    · intros; simp only [L, Prod.fst_add, Prod.snd_add, overlap_add_left]; ring
    · intros; simp only [L, Prod.fst_add, Prod.snd_add, overlap_add_right]; ring
    · intros; simp only [L, Prod.smul_fst, Prod.smul_snd, overlap_smul_left]; ring
    · intros; simp only [L, Prod.smul_fst, Prod.smul_snd, overlap_smul_right]; ring
  simp only [L, overlap_self] at h0
  have hr : a * weight w - weight v - weight z = 0 := by exact_mod_cast h0
  linarith [weight_nonneg z]

private def certify [DecidableEq E] (e : E) (M : CMatrix (R × T)) : Rule T E R R :=
  fun r t i => if e = i then corner M r t else 0

omit [DecidableEq R] in
private theorem certify_effect [DecidableEq E] (e : E) (M : CMatrix (R × T)) :
    effect (certify e M) = Mᴴ * M := by
  ext ⟨r,x⟩ ⟨t,y⟩
  simp [effect, certify, corner, innerStep, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, apply_ite Matrix.conjTranspose, ite_mul, mul_ite]

theorem local_bound [Nonempty E] {F : Rule T E R S} {G : Rule T E R U}
    {v : Space c E S → ℂ} {w : Space c E U → ℂ}
    (h : (v,w) ∈ paired c b s F G) {a : ℝ} (he : effect F ≤ (a : ℂ) • effect G) :
    weight v ≤ a * weight w := by
  classical
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr he)
  exact pair_compare h (certify e M) ((certify_effect e M).trans hM.symm)

end QuantumSwitch.Accuracy.Lower.Frame
