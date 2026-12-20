import QuantumSwitch.Circuits.First

/-!
# Fixed Kraus tensors for adaptive circuits

At a branch, concatenate the Kraus families of the children, retaining the
outcome in the disjoint sum. At a query, multiply by the queried operator
tensored with the identity. In particular each amplitude is linear separately
in every *named* queried matrix. The family is chosen before the inputs.
-/

open QIT Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S]
variable {T X Y Z R : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
variable {Ω : Finset S}

/-- Single-operator completely positive map. No unitarity assumption. -/
def ad (U : CMatrix T) : MatrixMap T T :=
  MatrixMap.ofKraus (fun _ : Unit => U)

@[simp] theorem ad_apply (U ρ : CMatrix T) : ad U ρ = U * ρ * Uᴴ := by
  simp [ad, MatrixMap.ofKraus]

theorem kron_ad_id (U : CMatrix T) :
    MatrixMap.kron (ad U) (Channel.idChannel R).map = ad (U ⊗ₖ (1 : CMatrix R)) := by
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,b'⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    ad_apply]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- A matrix-valued multilinear amplitude on the named slots in Ω.
Outside Ω its values do not depend on the filling. -/
structure SlotLinear (Ω : Finset S) (G : (S → CMatrix T) → Matrix Y X ℂ) : Prop where
  congr : ∀ U V, (∀ i ∈ Ω, U i = V i) → G U = G V
  add : ∀ i ∈ Ω, ∀ U A B, G (Function.update U i (A + B)) =
    G (Function.update U i A) + G (Function.update U i B)
  smul : ∀ i ∈ Ω, ∀ U (z : ℂ) A, G (Function.update U i (z • A)) =
    z • G (Function.update U i A)

variable {G : (S → CMatrix T) → Matrix Y X ℂ}

omit [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem SlotLinear.update_outside (h : SlotLinear Ω G) {s : S} (hs : s ∉ Ω)
    (U : S → CMatrix T) (A : CMatrix T) :
    G (Function.update U s A) = G U := by
  apply h.congr
  intro i hi
  exact Function.update_of_ne (show i ≠ s from fun e => hs (e ▸ hi)) _ _

omit [Fintype T] [DecidableEq T] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] in
theorem SlotLinear.mul_right (h : SlotLinear Ω G) (L : Matrix X Z ℂ) :
    SlotLinear Ω (fun U => G U * L) := by
  constructor
  · intro U V e
    rw [h.congr U V e]
  · intro i hi U A B
    rw [h.add i hi, Matrix.add_mul]
  · intro i hi U z A
    rw [h.smul i hi, Matrix.smul_mul]

omit [DecidableEq T] [Fintype Y] [DecidableEq Y] in
theorem SlotLinear.query {G : (S → CMatrix T) → Matrix Y (T × R) ℂ}
    (h : SlotLinear Ω G) {s : S} (hs : s ∉ Ω) :
    SlotLinear (insert s Ω) (fun U => G U * (U s ⊗ₖ (1 : CMatrix R))) := by
  constructor
  · intro U V e
    rw [h.congr U V (fun i hi => e i (Finset.mem_insert_of_mem hi)),
      e s (Finset.mem_insert_self _ _)]
  · intro i hi U A B
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp only [h.update_outside hs, Function.update_self, Matrix.add_kronecker, Matrix.mul_add]
    · have hn : s ≠ i := fun e => hs (e.symm ▸ hi)
      simp only [Function.update_of_ne hn, h.add i hi, Matrix.add_mul]
  · intro i hi U z A
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp only [h.update_outside hs, Function.update_self, Matrix.smul_kronecker, Matrix.mul_smul]
    · have hn : s ≠ i := fun e => hs (e.symm ▸ hi)
      simp only [Function.update_of_ne hn, h.smul i hi, Matrix.smul_mul]

theorem sum_kraus_sigma {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Fintype (K i)]
    (L : ∀ i, K i → Matrix Y X ℂ) :
    ∑ i, MatrixMap.ofKraus (L i) =
      MatrixMap.ofKraus (fun k : Σ i, K i => L k.1 k.2) := by
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.sum_apply, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_sigma]

theorem ofKraus_comp_ad {κ : Type} [Fintype κ] (L : κ → Matrix Y X ℂ)
    (U : CMatrix X) :
    (MatrixMap.ofKraus L).comp (ad U) = MatrixMap.ofKraus (fun i => L i * U) := by
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply, ad_apply]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

section Fixed
variable {D P F : Register}

abbrev homPorts (S : Type) (D : Register) : S → Ports := fun _ => Ports.endomorphism D

private def selected (c : Circuit (homPorts S D) P F Ω) (s : Option S)
    (U : S → CMatrix D) : MatrixMap P F :=
  match s with
  | none => c.run (fun j => ad (U j))
  | some t => c.runFirst t (fun j => ad (U j))

private theorem selected_kraus (c : Circuit (homPorts S D) P F Ω) (s : Option S) :
    ∃ K : Register, ∃ G : K → (S → CMatrix D) → Matrix F P ℂ,
      (∀ k, SlotLinear Ω (G k)) ∧ ∀ U,
        c.selected s U = MatrixMap.ofKraus (fun k => G k U) := by
  induction c generalizing s with
  | @finish P F E =>
    cases s with
    | none =>
      obtain ⟨L, hL⟩ := MatrixMap.exists_kraus_of_choi_psd E.map E.completelyPositive
      refine ⟨Register.of (P × F), fun k _ => L k, ?_, fun _ => hL⟩
      intro k
      constructor <;> simp
    | some t =>
      refine ⟨Register.of Empty, fun k => Empty.elim k, fun k => Empty.elim k, ?_⟩
      intro U
      apply LinearMap.ext
      intro ρ
      simp [selected, runFirst, MatrixMap.ofKraus, Register.of]
  | @query F Ω t ht R next ih =>
    by_cases test : s = none ∨ s = some t
    · obtain ⟨K, G, hG, hmap⟩ := ih none
      refine ⟨K, fun k U => G k U * (U t ⊗ₖ (1 : CMatrix R)), fun k => (hG k).query ht, ?_⟩
      intro U
      have e : (query t ht R next).selected s U =
          (next.selected none U).comp (MatrixMap.kron (ad (U t)) (Channel.idChannel R).map) := by
        rcases test with rfl | rfl
        · rfl
        · simp only [selected, runFirst, ite_true, run]
      rw [e, hmap, kron_ad_id, ofKraus_comp_ad]
    · refine ⟨Register.of Empty, fun k => Empty.elim k, fun k => Empty.elim k, ?_⟩
      intro U
      cases s with
      | none => exact (test (Or.inl rfl)).elim
      | some s =>
        have hne : t ≠ s := fun h => test (Or.inr (by rw [h]))
        apply LinearMap.ext
        intro ρ
        simp [selected, runFirst, hne, MatrixMap.ofKraus, Register.of]
  | @branch P F Ω ι inst Z M next ih =>
    classical
    choose K G hG hmap using fun i => ih i s
    choose L hL using fun i => MatrixMap.exists_kraus_of_choi_psd (M.op i) (M.cp i)
    refine ⟨Register.of (Σ i, (P × Z i) × (K i).basis),
      fun k U => G k.1 k.2.2 U * L k.1 k.2.1,
      fun k => (hG k.1 k.2.2).mul_right _, ?_⟩
    intro U
    have e : (branch M next).selected s U =
        ∑ i, ((next i).selected s U).comp (M.op i) := by cases s <;> rfl
    rw [e]
    refine Eq.trans ?_ (sum_kraus_sigma (K := fun i => (P × Z i) × (K i).basis)
      (fun i k => G i k.2 U * L i k.1))
    exact Finset.sum_congr rfl fun i _ => by
      rw [hmap i, hL i, MatrixMap.ofKraus_comp_ofKraus]

theorem run_kraus (c : Circuit (homPorts S D) P F Ω) :
    ∃ K : Register, ∃ G : K → (S → CMatrix D) → Matrix F P ℂ,
      (∀ k, SlotLinear Ω (G k)) ∧ ∀ U,
        c.run (fun j => ad (U j)) = MatrixMap.ofKraus (fun k => G k U) :=
  c.selected_kraus none

theorem runFirst_kraus (c : Circuit (homPorts S D) P F Ω) (s : S) :
    ∃ K : Register, ∃ G : K → (S → CMatrix D) → Matrix F P ℂ,
      (∀ k, SlotLinear Ω (G k)) ∧ ∀ U,
        c.runFirst s (fun j => ad (U j)) = MatrixMap.ofKraus (fun k => G k U) :=
  c.selected_kraus (some s)

end Fixed
end QuantumSwitch.Circuit
