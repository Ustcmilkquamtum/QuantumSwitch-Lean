import QuantumSwitch.Circuits.CombMerge
import QIT.Channels.Diamond

/-!
# Padding and known operations in a pure comb

A dummy query is fed a publicly fixed pure state. Its output is
discarded into a separate memory by a purified trace channel. This
construction works for unknown channels, including nonunital ones.
-/

open QIT Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Comb

variable {T X Y Z : Register} {n : ℕ} {ι : Type} [Fintype ι]

theorem exists_terminal (T : Register) (D : Channel X Y) :
    ∃ b : Comb T X Y 0, ∀ A, b.run A = D.map := by
  obtain ⟨K,hK⟩ := MatrixMap.exists_kraus_of_choi_psd D.map D.completelyPositive
  have h : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := hK ▸ D.tracePreserving
  have he : ∑ k, (K k)ᴴ * K k = 1 := by
    simpa [MatrixMap.krausAdjoint] using MatrixMap.krausAdjoint_one_of_tracePreserving K h
  exact ⟨finish (X.tensor Y) K he, fun _ => hK.symm⟩

private theorem instrument_gram {W : ι → Register} (M : Instrument X W)
    (L : ∀ i, X × W i → Matrix (W i) X ℂ) (h : ∀ i, M.op i = MatrixMap.ofKraus (L i)) :
    ∑ k : Σ i, X × W i, (L k.1 k.2)ᴴ * L k.1 k.2 = 1 := by
  ext i j
  have he := M.total (Matrix.single j i 1)
  simp only [h, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
    Matrix.trace_mul_cycle (L _ _), Matrix.trace_mul_single] at he
  by_cases hji : j = i
  · subst j
    simpa [Matrix.sum_apply, Fintype.sum_sigma] using he
  · simpa [Matrix.sum_apply, Fintype.sum_sigma, Matrix.trace_single_eq_of_ne j i (1 : ℂ) hji,
      Matrix.one_apply, Ne.symm hji] using he

theorem merge_instrument {W : ι → Register} (M : Instrument X W)
    (c : ∀ i, Comb T (W i) Y n) :
    ∃ b : Comb T X Y n, ∀ (A : Fin n → Channel T T) (ρ : CMatrix X),
      b.run (fun j => (A j).map) ρ = ∑ i, (c i).run (fun j => (A j).map) (M.op i ρ) := by
  classical
  choose L hL using fun i => MatrixMap.exists_kraus_of_choi_psd (M.op i) (M.cp i)
  obtain ⟨b,hb⟩ := merge (X := X) (Z := fun k : Σ i, X × W i => W k.1)
    (fun k => L k.1 k.2) (instrument_gram M L hL) (fun k => c k.1)
  refine ⟨b, ?_⟩
  intro A ρ
  rw [hb, Fintype.sum_sigma]
  simp only [hL, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, map_sum]

theorem pre (c : Comb T Z Y n) (L : Channel X Z) :
    ∃ b : Comb T X Y n, ∀ (A : Fin n → Channel T T) (ρ : CMatrix X),
      b.run (fun j => (A j).map) ρ = c.run (fun j => (A j).map) (L.map ρ) := by
  obtain ⟨K,hK⟩ := MatrixMap.exists_kraus_of_choi_psd L.map L.completelyPositive
  have h : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := hK ▸ L.tracePreserving
  have he : ∑ k, (K k)ᴴ * K k = 1 := by
    simpa [MatrixMap.krausAdjoint] using MatrixMap.krausAdjoint_one_of_tracePreserving K h
  obtain ⟨b,hb⟩ := merge (X := X) (Z := fun _ : X × Z => Z) K he (fun _ => c)
  refine ⟨b, ?_⟩
  intro A ρ
  rw [hb, hK]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, map_sum]

private def inject (X : Register) (t : T) : Matrix (T × X) X ℂ :=
  Matrix.of fun a x => if a = (t,x) then 1 else 0

private theorem inject_isometry (X : Register) (t : T) :
    (inject X t)ᴴ * inject X t = 1 := by
  ext x y
  simp [Matrix.mul_apply, inject, Matrix.one_apply, eq_comm]

private theorem inject_state (t : T) (ρ : CMatrix X) :
    inject X t * ρ * (inject X t)ᴴ = Matrix.kronecker (Matrix.single t t 1) ρ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.mul_apply, inject, Matrix.single_apply, ite_and, eq_comm, Matrix.kronecker]
  split_ifs <;> simp_all

theorem dummy (c : Comb T X Y n) (t : T) :
    ∃ b : Comb T X Y (n+1), ∀ A : Fin (n+1) → Channel T T,
      b.run (fun j => (A j).map) = c.run (fun j => (A j.succ).map) := by
  obtain ⟨d,hd⟩ := c.pre (X := T.tensor X) (Channel.traceOutLeft T X)
  refine ⟨step X (inject X t) (inject_isometry X t) d, ?_⟩
  intro A
  apply LinearMap.ext
  intro ρ
  rw [run_step_apply, hd (fun j => A j.succ), inject_state, MatrixMap.kron_apply_kronecker]
  change c.run _ (partialTraceA (Matrix.kronecker ((A 0).map (Matrix.single t t 1))
    ((Channel.idChannel X).map ρ))) = _
  rw [partialTraceA_kronecker, (A 0).tracePreserving, Matrix.trace_single_eq_same, matrixScale_one]
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Use the next query directly on the target input, carrying its memory along. -/
def query {R : Register} (c : Comb T (T.tensor R) Y n) :
    Comb T (T.tensor R) Y (n+1) :=
  step R 1 (by simp) c

theorem run_query {R : Register} (c : Comb T (T.tensor R) Y n)
    (A : Fin (n+1) → MatrixMap T T) :
    c.query.run A = (c.run (fun j => A j.succ)).comp
      (MatrixMap.kron (A 0) (Channel.idChannel R).map) := by
  apply LinearMap.ext
  intro ρ
  rw [query, run_step_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

end QuantumSwitch.Comb
