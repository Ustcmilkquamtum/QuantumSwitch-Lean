import QuantumSwitch.Channels.Words

/-!
# Coherent routing for a binary flag word

A single bank of unknown isometries and a single bank of known
isometries suffice for every branch. The unused outputs are put in a
canonical order indexed by the total number of zero flags. Hence the
auxiliary output is identical across words of a fixed weight.
-/

namespace QuantumSwitch.Resource

open QIT Matrix

noncomputable section

abbrev Flags (n : ℕ) := Words n (Fin 2)

variable {n : ℕ}

def zeros (x : Flags n) := Fintype.card {i : Fin n // x i = 0}

def count (x : Flags n) : Fin (n+1) :=
  ⟨zeros x, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin, zeros] using!
      Fintype.card_subtype_le (fun i : Fin n => x i = 0))⟩

theorem count_eq (x y : Flags n) : count x = count y ↔ zeros x = zeros y := by
  exact Fin.ext_iff

/-- In this ordering the auxiliary wires called on the unknown isometry
come first. -/
def ordered (x : Flags n) : Flags n := fun j => if j.val < zeros x then 0 else 1

theorem ordered_eq {x y : Flags n} (h : zeros x = zeros y) : ordered x = ordered y := by
  funext i
  unfold ordered
  rw [h]

private theorem ordered_zero (x : Flags n) (j : Fin n) :
    ordered x j = 0 ↔ j.val < zeros x := by
  simp [ordered]

private def positions (x : Flags n) : {j : Fin n // ordered x j = 0} ≃ Fin (zeros x) where
  toFun j := ⟨j.val.val, (ordered_zero x j.val).mp j.property⟩
  invFun i :=
    let k : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ (count x).isLt)⟩
    ⟨k, (ordered_zero x k).mpr i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ordered_zeros (x : Flags n) : zeros (ordered x) = zeros x :=
  (Fintype.card_congr (positions x)).trans (Fintype.card_fin _)

theorem exists_sorter (x : Flags n) :
    ∃ s : Equiv.Perm (Fin n), ∀ i, ordered x (s i) = 0 ↔ x i = 0 := by
  let p := fun i : Fin n => x i = 0
  let q := fun i : Fin n => ordered x i = 0
  have h : Fintype.card {i // p i} = Fintype.card {i // q i} := (ordered_zeros x).symm
  have hc : Fintype.card {i // ¬p i} = Fintype.card {i // ¬q i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  let a := Fintype.equivOfCardEq h
  let b := Fintype.equivOfCardEq hc
  let s := (Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl q))
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (Equiv.sumCompl p).surjective i
  simp only [s, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j => exact iff_of_true (a j).property j.property
  | inr j => exact iff_of_false (b j).property j.property

def sorter (x : Flags n) : Equiv.Perm (Fin n) := (exists_sorter x).choose

theorem sorter_spec (x : Flags n) (i : Fin n) :
    ordered x (sorter x i) = 0 ↔ x i = 0 := (exists_sorter x).choose_spec i

private def active (x : Flags n) {D : Type} (u : Words n D × Words n D) :
    Words n D × Words n D :=
  (fun i => if x i = 0 then u.2 i else u.1 i,
   fun i => if x i = 0 then u.1 i else u.2 i)

private theorem active_inv (x : Flags n) {D : Type} :
    Function.Involutive (active (D := D) x) := by
  intro u
  apply Prod.ext <;> funext i <;> by_cases h : x i = 0 <;> simp [active, h]

/-- Route the data inputs and auxiliaries to the two banks. -/
def route (D : Type) (x : Flags n) :
    (Words n D × Words n D) ≃ (Words n D × Words n D) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (sorter x).symm (Equiv.refl D))).trans
    (active_inv x).toPerm

theorem route_fst {D : Type} (x : Flags n) (u : Words n D × Words n D) (i : Fin n) :
    (route D x u).1 i = if x i = 0 then u.2 (sorter x i) else u.1 i := rfl

theorem route_snd {D : Type} (x : Flags n) (u : Words n D × Words n D) (i : Fin n) :
    (route D x u).2 i = if x i = 0 then u.1 i else u.2 (sorter x i) := rfl

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (V₀ V : ReferenceIsometry T Z)

def data (x : Flags n) : ReferenceIsometry (Words n T) (Words n Z) :=
  Words.tensorIso fun i => if x i = 0 then V₀ else V

def auxiliary (x : Flags n) : ReferenceIsometry (Words n T) (Words n Z) :=
  data V V₀ (ordered x)

theorem auxiliary_eq {x y : Flags n} (h : zeros x = zeros y) :
    auxiliary V₀ V x = auxiliary V₀ V y := by
  rw [auxiliary, auxiliary, ordered_eq h]

def power (n : ℕ) : ReferenceIsometry (Words n T) (Words n Z) :=
  Words.tensorIso fun _ : Fin n => V

theorem routed_entry (x : Flags n) (z : Words n Z × Words n Z)
    (t : Words n T × Words n T) :
    (power V n).matrix (route Z x z).1 (route T x t).1 *
    (power V₀ n).matrix (route Z x z).2 (route T x t).2 =
      (data V₀ V x).matrix z.1 t.1 * (auxiliary V₀ V x).matrix z.2 t.2 := by
  simp only [power, auxiliary, data, Words.tensorIso, Words.tensor_entry]
  rw [← Equiv.prod_comp (sorter x) (fun i => (if ordered x i = 0 then V else V₀).matrix
    (z.2 i) (t.2 i)), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = 0 <;> simp [route_fst, route_snd, sorter_spec, h, mul_comm]

end

end QuantumSwitch.Resource
