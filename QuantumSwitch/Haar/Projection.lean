import QuantumSwitch.Haar.RowModes
import QuantumSwitch.Haar.ColumnNorm

/-!
# Projection of a conjugate contraction onto holomorphic polynomials

This is the scalar coordinate form of (qh-conjugate), including the
zero space in degree minus one. Orthogonality is tested on *all*
holomorphic polynomials.
-/

open QIT Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
  {m : ℕ} (ι : K ↪ E)

theorem resolved_entry (hd : 0 < gap E K) (a : E) (i : K) {p : Poly E K}
    (hp : p.IsHomogeneous m) :
    Resolves ι m (rates K m) (fun V => conj (V.val a (ι i)) * evaluate ι p V) := by
  refine mon_induction (P := fun p =>
    Resolves ι m (rates K m) (fun V => conj (V.val a (ι i)) * evaluate ι p V)) ?_ ?_ ?_ ?_ hp
  · simpa [evaluate] using Resolves.zero ι m (rates K m)
  · intro u w hu hw
    simpa only [evaluate,map_add,mul_add] using hu.add hw
  · intro c u hu
    simpa only [evaluate,map_smul,smul_eq_mul,mul_left_comm] using hu.scale c
  intro b v
  have he : slice ι a (packet b (Pi.single (i,v) 1)) =
      fun V => conj (V.val a (ι i)) * evaluate ι (mon b v) V := by
    funext V
    rw [slice,sum_eq_single_of_mem i (mem_univ _)]
    · rw [packet_single,ite_eq_left rfl]
    intro u _ hu
    rw [packet_single,ite_eq_right hu]
    simp [evaluate]
  rw [← he]
  exact resolved_packet _ _ _ _ hd

theorem resolved_contraction {f : K → E → Poly E K}
    (hd : 0 < gap E K) (hf : ∀ i a, (f i a).IsHomogeneous m) :
    Resolves ι m (rates K m) (contraction ι f) := by
  rw [contraction_rows]
  refine Resolves.sum univ (F := fun a => slice ι a (fun i => f i a)) fun a _ => ?_
  exact Resolves.sum univ (F := fun i V => conj (V.val a (ι i)) * evaluate ι (f i a) V)
    (fun i _ => resolved_entry ι hd a i (hf i a))

theorem conjugate_projection {f : K → E → Poly E K} (hgap : Fintype.card K < Fintype.card E)
    (hf : ∀ i a, (f i a).IsHomogeneous m) :
    ∃ p : Poly E K, p.IsHomogeneous (m-1) ∧ (m = 0 → p = 0) ∧
      (∀ q, pairing (evaluate ι q) (fun V => contraction ι f V - evaluate ι p V) = 0) ∧
      ((Fintype.card E : ℝ) - Fintype.card K) *
        (∫ V, ‖contraction ι f V - evaluate ι p V‖^2 ∂unitaryHaarMeasure) ≤
        ∑ i, ∑ a, ∫ V, ‖evaluate ι (f i a) V‖^2 ∂unitaryHaarMeasure := by
  have hd : 0 < gap E K := sub_pos.mpr (by exact_mod_cast hgap)
  obtain ⟨p,hp,h₀,F,hF,he⟩ := resolved_contraction ι hd hf
  obtain ⟨ho,hr⟩ := gap_bound (regular_contraction ι f) hd (fun _ hs => rate_nonneg hs) hF he
  exact ⟨p,hp,h₀,ho,hr.trans (contraction_energy ι f)⟩

end QuantumSwitch.Haar
