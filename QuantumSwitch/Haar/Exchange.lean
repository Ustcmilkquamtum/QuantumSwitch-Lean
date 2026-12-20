import QuantumSwitch.Haar.ChannelCost

/-! # Exchanging the two free polynomial alphabets before evaluation -/

open Finset Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K R : Type} {p : BiPoly E K} {n m : ℕ}

def exchange : BiPoly E K →ₐ[ℂ] BiPoly E K := rename Sum.swap

theorem exchange_tensor (f g : Poly E K) :
    exchange (pureTensor f g) = pureTensor g f := by
  rw [exchange,pureTensor,pureTensor,map_mul,rename_rename,rename_rename,mul_comm]
  rfl

theorem BiHom.exchange_degree (hp : BiHom n m p) : BiHom m n (exchange p) := by
  refine hp.induction (P := fun q => BiHom m n (exchange q)) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact zero _ _
  · intro a b ha hb; rw [map_add]; exact ha.add hb
  · intro z a ha; rw [map_smul]; exact ha.smul z
  intro f hf g hg
  rw [exchange_tensor]
  exact tensor hg hf

theorem BiHom.exchange_mixed (hp : BiHom n m p) (x y : E × K) :
    mixed x y (exchange p) = exchange (mixed y x p) := by
  refine hp.induction (P := fun q => mixed x y (exchange q) = exchange (mixed y x q)) ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb; rw [map_add,mixed_add,mixed_add,map_add,ha,hb]
  · intro z a ha; rw [map_smul,mixed_smul,mixed_smul,map_smul,ha]
  intro f hf g hg
  rw [exchange_tensor,mixed_tensor,mixed_tensor,exchange_tensor]

theorem exchange_value (W V : Matrix E K ℂ) (p : BiPoly E K) :
    bvalue W V (exchange p) = bvalue V W p := by
  have h : (bvalue W V).comp exchange = bvalue V W := by
    apply MvPolynomial.algHom_ext
    rintro (x|y) <;> simp [exchange]
  exact DFunLike.congr_fun h p

def exchanged (F : Coeffs K R) : Coeffs K R := fun a b => exchange (F a b)

variable [Fintype K]

def reverseOpen (F : Coeffs K R) (i j : R) : BiPoly (K × R) K :=
  ∑ a, ∑ b, ∑ c, mixed ((b,i),c) ((c,j),a) (F a b)

theorem exchange_open {F : Coeffs K R} (hf : ∀ a b, BiHom n m (F a b)) (i j : R) :
    opened (exchanged F) j i = exchange (reverseOpen F i j) := by
  simp only [opened,exchanged,reverseOpen,map_sum,fun a b => (hf a b).exchange_mixed]

variable [Fintype R] [DecidableEq K] [DecidableEq R] [Nonempty K] [Nonempty R]
  (ι : K ↪ K × R)

theorem exchange_size (F : Coeffs K R) (X : Pairs (K × R)) :
    sizeAt ι (exchanged F) X = sizeAt ι F X.swap := by
  simp only [sizeAt,exchanged,ev_apply,exchange_value,Prod.fst_swap,Prod.snd_swap]

end QuantumSwitch.Haar
