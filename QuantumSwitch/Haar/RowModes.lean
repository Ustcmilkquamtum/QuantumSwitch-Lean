import QuantumSwitch.Haar.Spectrum
import QuantumSwitch.Haar.Resolution

/-! # The transverse modes of a contraction with a fixed outer row -/

open QIT Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
  {m : ℕ} {s : ℝ} (ι : K ↪ E)

def rates (K : Type) [Fintype K] [DecidableEq K] (m : ℕ) : Finset ℝ :=
  univ.image (replacement_pos (K := K) (m := m)).isHermitian.eigenvalues

theorem rate_nonneg (hs : s ∈ rates K m) : 0 ≤ s := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  exact (Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
    replacement_pos.isHermitian).mp replacement_pos i

theorem eigen_slice (a : E) {f : K → Poly E K} (hf : ∀ i, (f i).IsHomogeneous m)
    (he : sweep f = (s : ℂ) • f) (hd : 0 < gap E K) (hs : s ∈ rates K m) :
    Resolves ι m (rates K m) (slice ι a f) := by
  let z : ℂ := ↑(gap E K + s)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_pos_of_nonneg hd (rate_nonneg hs)).ne'
  let q := divergencePoly a f
  let p := z⁻¹ • q
  obtain ⟨hq,h₀⟩ := divergence_degree hf a
  refine Resolves.single (p := p) hs (homogeneous_smul hq z⁻¹)
    (fun h => by unfold p q; rw [h₀ h,smul_zero]) ?_
  have hr := regular_slice ι a f
  have hp := regular_evaluate ι p
  refine ⟨hr.sub hp, fun {g} hg => ?_⟩
  rw [energy_sub ι hg hr hp,energy_holo,sub_zero,energy_slice ι a f hg,he,slice_smul]
  have hid :
      (fun V => (gap E K : ℂ) * slice ι a f V + (s : ℂ) * slice ι a f V - evaluate ι q V) =
        fun V => z * (slice ι a f V - evaluate ι p V) := by
    funext V
    have h1 : z * evaluate ι p V = evaluate ι q V := by
      simp only [p,evaluate,map_smul,smul_eq_mul]
      exact mul_inv_cancel_left₀ hz _
    rw [mul_sub,h1,← add_mul]
    simp [z]
  rw [hid,pairing_mul]

theorem resolved_packet (a : E) (b : Fin m → E) (v : Labels K m → ℂ)
    (hd : 0 < gap E K) : Resolves ι m (rates K m) (slice ι a (packet b v)) := by
  refine positive_induction (P := fun u => Resolves ι m (rates K m) (slice ι a (packet b u)))
    replacement_pos ?_ ?_ ?_ ?_ v
  · rw [map_zero]
    have he : slice ι a 0 = fun _ => 0 := by funext V; simp [slice,evaluate]
    rw [he]; exact Resolves.zero _ _ _
  · intro u w hu hw; rw [map_add,slice_add]; exact hu.add hw
  · intro z u hu; rw [map_smul,slice_smul]; exact hu.scale z
  intro i u hu
  refine eigen_slice ι a (packet_degree b u) ?_ hd (mem_image_of_mem _ (mem_univ i))
  rw [sweep_packet,hu,map_smul]

end QuantumSwitch.Haar
