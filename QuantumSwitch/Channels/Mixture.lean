import QuantumSwitch.Channels.Switch
import QuantumSwitch.Channels.Hybrid
import QuantumSwitch.Channels.WireMaps
import QuantumSwitch.Stinespring.Programming.TraceEstimates

/-!
# Mixtures, the switch, and the complete error

Linearity of the switch in its first input follows by acting on the
input-first Choi matrix separately for each Kraus operator of the second
channel. The estimate controls arbitrary external references.
-/

namespace QuantumSwitch

open QIT Matrix Wires

noncomputable section

variable {T Z I : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  [Fintype I]

def Mixture (F : ℝ) (P A B : Channel T Z) : Prop :=
  ∀ X, P.map X = (F : ℂ) • A.map X + ((1 - F : ℝ) : ℂ) • B.map X

namespace Mixture

variable {F : ℝ}

theorem complete {P A B : Channel T Z} (h : Mixture F P A B) (hF : F ≤ 1) :
    CompleteBound P A (1 - F) := by
  intro R _ _ ρ
  let p := (P.prod (Channel.idChannel R)).applyState ρ
  let a := (A.prod (Channel.idChannel R)).applyState ρ
  let b := (B.prod (Channel.idChannel R)).applyState ρ
  have he : p.matrix = (F : ℂ) • a.matrix + ((1 - F : ℝ) : ℂ) • b.matrix := by
    change (P.prod (Channel.idChannel R)).map ρ.matrix =
      (F : ℂ) • (A.prod (Channel.idChannel R)).map ρ.matrix +
        ((1 - F : ℝ) : ℂ) • (B.prod (Channel.idChannel R)).map ρ.matrix
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [prod_id_entry, h _, Matrix.smul_apply, Matrix.add_apply]
  have hm : p.matrix - a.matrix = ((1 - F : ℝ) : ℂ) • (b.matrix - a.matrix) := by
    rw [he]
    push_cast
    module
  change (1/2 : ℝ) * traceNorm (p.matrix - a.matrix) ≤ _
  rw [hm]
  have h' := DME.traceNorm_sub_le b.matrix a.matrix
  rw [DME.traceNorm_state, DME.traceNorm_state] at h'
  have hp := (traceNorm_real_smul_le (sub_nonneg.mpr hF) (b.matrix - a.matrix)).trans
    (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hF))
  linarith

theorem post {P A B : Channel T T} (h : Mixture F P A B) (C : Channel T Z) :
    Mixture F (C.comp P) (C.comp A) (C.comp B) := by
  intro X
  rw [Wires.comp_map, Wires.comp_map, Wires.comp_map, h, map_add, map_smul, map_smul]

private theorem choi_affine (L A B : MatrixMap T Z)
    (h : ∀ X, L X = (F : ℂ) • A X + ((1-F : ℝ) : ℂ) • B X) :
    MatrixMap.choi L =
      (F : ℂ) • MatrixMap.choi A + ((1-F : ℝ) : ℂ) • MatrixMap.choi B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrFun (congrFun (h (Matrix.single i k 1)) j) l

private theorem transformed {P A B : Channel T T} (h : Mixture F P A B)
    (f : MatrixMap T Z) (X : CMatrix Z) :
    MatrixMap.ofKraus (fun i => f (P.kraus i)) X =
      (F : ℂ) • MatrixMap.ofKraus (fun i => f (A.kraus i)) X +
      ((1-F : ℝ) : ℂ) • MatrixMap.ofKraus (fun i => f (B.kraus i)) X := by
  let L := MatrixMap.ofKraus (fun i => f (P.kraus i))
  let R₁ := MatrixMap.ofKraus (fun i => f (A.kraus i))
  let R₂ := MatrixMap.ofKraus (fun i => f (B.kraus i))
  let R := (F : ℂ) • R₁ + ((1-F : ℝ) : ℂ) • R₂
  have he : L = R := by
    apply MatrixMap.choi_inj
    rw [choi_affine (F := F) R R₁ R₂ (fun _ => rfl)]
    unfold L R₁ R₂
    rw [choi_kraus_transform, choi_kraus_transform, choi_kraus_transform,
      ← P.map_eq_ofKraus, ← A.map_eq_ofKraus, ← B.map_eq_ofKraus,
      choi_affine P.map A.map B.map h]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact DFunLike.congr_fun he X

theorem switch {P A B : Channel T T} (h : Mixture F P A B) (C : Channel T T) :
    Mixture F (qSwitch P C) (qSwitch A C) (qSwitch B C) := by
  intro X
  have hsw (G : Channel T T) :
      (qSwitch G C).map X = ∑ j,
        MatrixMap.ofKraus (fun i => switchOpLeft (C.kraus j) (G.kraus i)) X := by
    rw [qSwitch_map_eq_ofKraus G C G.map_eq_ofKraus C.map_eq_ofKraus]
    change switchMap G.kraus C.kraus X = _
    rw [switchMap_apply, Finset.sum_comm]
    rfl
  rw [hsw P, hsw A, hsw B]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => transformed h (switchOpLeft (C.kraus j)) X

end Mixture

end

end QuantumSwitch
