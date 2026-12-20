import Paper.Exact.Target

/-!
# The two terminal causal tests of Theorem S2.4

Each test is twice the signed pairing in the paper. Multiplying by two
keeps every expression polynomial and avoids an unnecessary real-part
coercion. Terminal normalization must annihilate the test associated with
each order, whereas the required output fixes the sum to 2W.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open scoped Matrix ComplexConjugate

def E (i j : Bit) : Q := Matrix.single i j 1

@[simp] theorem E_apply (i j u t : Bit) :
    E i j u t = if i = u ∧ j = t then 1 else 0 := rfl

theorem sum_E : E 0 0 + E 1 1 = 1 := by
  simpa only [E, Fin.sum_univ_two] using (Matrix.sum_single_one (m := Bit) (α := ℂ))

/-- The amplitude coefficient on the ordered wires of S2.C. -/
def wire (G : Form P) (p t i j k l f u : Bit) : ℂ :=
  G (E j i) (E l k) (f, u) (p, t)

/-- Matrix-unit recovery is inverse to bilinear contraction. -/
theorem recover_wire (G : Form P) (X Y : Q) (p t f u : Bit) :
    G X Y (f, u) (p, t) =
      ∑ j, ∑ i, ∑ l, ∑ k, X j i * Y l k * wire G p t i j k l f u := by
  have expand (M : Q) : M = ∑ j, ∑ i, M j i • E j i := by
    simpa [E] using Matrix.matrix_eq_sum_single M
  conv_lhs =>
    rw [expand X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, Matrix.sum_apply,
      LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [expand Y]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, wire, mul_assoc]

/-- A diagonal entry of the future partial trace for a single vector. -/
def energy (G : Form P) (p t : Bit) (X Y : Q) : ℂ :=
  ∑ f : Bit, ∑ u : Bit, conj (G X Y (f,u) (p,t)) * G X Y (f,u) (p,t)

def gap (G : Form P) (t : Bit) (X Y : Q) : ℂ :=
  energy G 1 t X Y - energy G 0 t X Y

/-- A first. Both differences compare only the output legs of B. -/
def testA (G : Form P) : ℂ :=
  (gap G 0 (E 1 0) (E 0 0) - gap G 0 (E 1 0) (E 1 0)) +
  (gap G 1 (E 0 1) (E 1 1) - gap G 1 (E 0 1) (E 0 1))

/-- B first. Both differences compare only the output legs of A. -/
def testB (G : Form P) : ℂ :=
  (gap G 1 (E 1 1) (E 0 0) - gap G 1 (E 0 1) (E 0 0)) +
  (gap G 1 (E 0 1) (E 1 1) - gap G 1 (E 1 1) (E 1 1))

/-- Twice the real quadratic combination of the SWITCH coefficient
and the bypass coefficient at the identity. -/
def cost (n : Coeff) : ℂ :=
  2 * (conj n.e * n.e) + conj n.e * n.b 1 + conj (conj n.e * n.b 1)

namespace Coeff.represents

variable {G : Form P} {n : Coeff} (h : n.represents G)
include h

theorem entry (X Y : Q) (f p u t : Bit) :
    G X Y (f,u) (p,t) =
      if f = p then
        n.e * (if f = 0 then (Y * X) u t else (X * Y) u t) +
        (n.b Y * X u t + n.c X * Y u t + n.l X Y * (1 : Q) u t)
      else 0 := by
  rw [h X Y]
  by_cases hfp : f = p
  · subst p
    by_cases hf : f = 0 <;> simp [switched, common, diagOp, hf]
  · simp [switched, common, diagOp, hfp]

theorem gap_same {X Y : Q} (hc : X * Y = Y * X) (t : Bit) : gap G t X Y = 0 := by
  simp [gap, energy, h.entry, hc, Fin.sum_univ_two]

theorem gap_A0 :
    gap G 0 (E 1 0) (E 0 0) =
      conj n.e * n.e + conj n.e * n.b (E 0 0) + conj (n.b (E 0 0)) * n.e := by
  simp [gap, energy, h.entry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

theorem gap_A1 :
    gap G 1 (E 0 1) (E 1 1) =
      conj n.e * n.e + conj n.e * n.b (E 1 1) + conj (n.b (E 1 1)) * n.e := by
  simp [gap, energy, h.entry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

theorem gap_B0 :
    gap G 1 (E 0 1) (E 0 0) =
      -(conj n.e * n.e + conj n.e * n.b (E 0 0) + conj (n.b (E 0 0)) * n.e) := by
  simp [gap, energy, h.entry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

theorem orderA : testA G = cost n := by
  rw [testA, h.gap_A0, h.gap_A1, h.gap_same (X := E 1 0) (Y := E 1 0) rfl,
    h.gap_same (X := E 0 1) (Y := E 0 1) rfl, cost, ← sum_E, map_add]
  simp only [map_add, map_mul, starRingEnd_self_apply]
  ring

theorem orderB : testB G = cost n := by
  have hc : E 1 1 * E 0 0 = E 0 0 * E 1 1 := by
    ext u t
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [testB, h.gap_B0, h.gap_A1, h.gap_same hc,
    h.gap_same (X := E 1 1) (Y := E 1 1) rfl, cost, ← sum_E, map_add]
  simp only [map_add, map_mul, starRingEnd_self_apply]
  ring

end Coeff.represents

variable {K : Type} [Fintype K] {G : K → Form P}

theorem causalA (h : ∀ (p t i j k l l' : Bit),
    (∑ a, energy (G a) p t (E j i) (E l k)) =
    ∑ a, energy (G a) p t (E j i) (E l' k)) :
    ∑ a, testA (G a) = 0 := by
  simp only [testA, gap, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h 1 0 0 1 0 0 1, h 0 0 0 1 0 0 1, h 1 1 1 0 1 1 0, h 0 1 1 0 1 1 0]
  simp

theorem causalB (h : ∀ (p t i j j' k l : Bit),
    (∑ a, energy (G a) p t (E j i) (E l k)) =
    ∑ a, energy (G a) p t (E j' i) (E l k)) :
    ∑ a, testB (G a) = 0 := by
  simp only [testB, gap, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h 1 1 1 1 0 0 0, h 0 1 1 1 0 0 0, h 1 1 1 0 1 1 1, h 0 1 1 0 1 1 1]
  simp

theorem Target.sum_cost {W : ℂ} (h : Target G W) {n : K → Coeff}
    (hn : ∀ k, (n k).represents (G k)) : ∑ k, cost (n k) = 2 * W := by
  simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum,
    h.weight hn, h.mixed_identity hn, map_zero, add_zero]

/-- Theorem S2.4, the final contradiction at the process-vector level.
The hypotheses will be obtained respectively from the target channel
and the terminal instrument in each causal order. -/
theorem no_causal_target {W : ℂ} (hW : W ≠ 0) (h : Target G W)
    (firstA : K → Bool)
    (hcausal : ∑ k, (if firstA k then testA (G k) else testB (G k)) = 0) : False := by
  obtain ⟨n, hn⟩ := h.fixed
  have eq (k : K) : (if firstA k then testA (G k) else testB (G k)) = cost (n k) := by
    split
    · exact (hn k).orderA
    · exact (hn k).orderB
  simp only [eq, h.sum_cost hn] at hcausal
  exact (mul_ne_zero two_ne_zero hW) hcausal

end QuantumSwitch.Paper.Exact
