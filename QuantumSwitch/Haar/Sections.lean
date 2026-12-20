import QuantumSwitch.Haar.Double

/-! # Slicing a bihomogeneous polynomial and integrating the slices -/

open QIT Finset MeasureTheory MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n m : ℕ} {p : BiPoly E K}

def fixR (V : Matrix E K ℂ) : BiPoly E K →ₐ[ℂ] Poly E K :=
  aeval (Sum.elim X (fun y => C (V y.1 y.2)))

def fixL (W : Matrix E K ℂ) : BiPoly E K →ₐ[ℂ] Poly E K :=
  aeval (Sum.elim (fun x => C (W x.1 x.2)) X)

theorem value_fixR (W V : Matrix E K ℂ) (p : BiPoly E K) :
    value W (fixR V p) = bvalue W V p := by
  suffices h : (value W).comp (fixR V) = bvalue W V from DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  rintro (⟨a,i⟩|⟨a,i⟩) <;> simp [fixR,value,bvalue]

theorem value_fixL (W V : Matrix E K ℂ) (p : BiPoly E K) :
    value V (fixL W p) = bvalue W V p := by
  suffices h : (value V).comp (fixL W) = bvalue W V from DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  rintro (⟨a,i⟩|⟨a,i⟩) <;> simp [fixL,value,bvalue]

theorem coeff_fix (W : Matrix E K ℂ) (p : Poly E K) :
    aeval (fun x : E × K => C (W x.1 x.2) : E × K → Poly E K) p = C (value W p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [value]
  | add f g ih ig => simp only [map_add,ih,ig]
  | mul_X f x ih => rw [map_mul,aeval_X,ih,map_mul,map_mul]; simp [value]

theorem BiHom.fixR_hom (hp : BiHom n m p) (V : Matrix E K ℂ) :
    (fixR V p).IsHomogeneous n := by
  refine hp.induction (P := fun q => (fixR V q).IsHomogeneous n) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact isHomogeneous_zero ..
  · intro u v hu hv; rw [map_add]; exact hu.add hv
  · intro z f hf; rw [map_smul]; exact Submodule.smul_mem (homogeneousSubmodule _ ℂ _) z hf
  intro f hf g _
  have h₁ : aeval (X (R := ℂ) : E × K → Poly E K) f = f := by simp
  have h₂ := coeff_fix V g
  rw [fixR,pureTensor,map_mul,aeval_rename,aeval_rename]
  change aeval X f * aeval (fun y : E × K => C (V y.1 y.2)) g ∈ homogeneousSubmodule _ ℂ n
  rw [h₁,h₂,mul_comm,← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hf

theorem BiHom.fixL_hom (hp : BiHom n m p) (W : Matrix E K ℂ) :
    (fixL W p).IsHomogeneous m := by
  refine hp.induction (P := fun q => (fixL W q).IsHomogeneous m) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact isHomogeneous_zero ..
  · intro u v hu hv; rw [map_add]; exact hu.add hv
  · intro z f hf; rw [map_smul]; exact Submodule.smul_mem (homogeneousSubmodule _ ℂ _) z hf
  intro f _ g hg
  have h₁ : aeval (X (R := ℂ) : E × K → Poly E K) g = g := by simp
  have h₂ := coeff_fix W f
  rw [fixL,pureTensor,map_mul,aeval_rename,aeval_rename]
  change aeval (fun x : E × K => C (W x.1 x.2)) f * aeval X g ∈ homogeneousSubmodule _ ℂ m
  rw [h₁,h₂,← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hg

end QuantumSwitch.Haar
